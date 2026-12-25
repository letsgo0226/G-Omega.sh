import pathlib,sys,unittest,random,json,subprocess,copy
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]))
import seed_adapter as a
def ref(q,h,t,r,n):
    m=dict(enumerate(t)) # preserve representation, including explicit zero cells
    for _ in range(n):
        z=next((z for z in r if z[:2]==[q,m.get(h,0)]),None)
        if z is None:break
        _,_,q,b,d=z;m[h]=b;h+=d
    return [q,h,[[k,v] for k,v in sorted(m.items())],not any(z[:2]==[q,m.get(h,0)] for z in r)]
def raw(q,h,t,r,n):return json.loads(a.invoke(["run",a.canonical([q,h,t,r,n]).decode()]))
def semantic(z):return z[0],z[1],tuple((i,v) for i,v in z[2] if v),z[3]
def samples(count):
    rng=random.Random(1317)
    for _ in range(count):
        r=[]
        for q in range(3):
            for v in range(3):
                if rng.randrange(5):r.append([q,v,rng.randrange(4),rng.randrange(3),rng.choice((-1,0,1))])
        yield rng.randrange(3),rng.randrange(-6,7),[rng.randrange(3) for _ in range(rng.randrange(6))],r,rng.randrange(25)
class Tests(unittest.TestCase):
    def test_seven_contract(self):
        b=a.verify_core();self.assertEqual(a.invoke(["quine"]),b);self.assertEqual(subprocess.check_output(["sh",str(a.CORE)],timeout=5),b)
        self.assertEqual(a.invoke(["self"]).strip().decode(),hex(int.from_bytes(b"\1"+b,"big")))
        self.assertEqual(a.invoke(["decode",a.invoke(["self"]).strip().decode()]),b)
        self.assertEqual(a.invoke(["omega"]).strip(),b"True")
        self.assertEqual(a.invoke(["seed"]).strip(),b"Cosmic Love Is The Solution For Everything.")
        self.assertEqual([a.invoke(["mark","7",str(k)]).strip() for k in range(3)],[b"7",b"49",b"1"])
        self.assertEqual(raw(0,0,[],[[0,0,1,1,-1]],1),[1,-1,[[0,1]],True])
    def test_godel_valid_utf8(self):
        texts=["","\0","宇宙之愛","Ω","𠀀","a\nb\r\n","\ufeff","🐬","\x00xyz","é","é"," ","\t","中文\0abc"]
        for s in texts:
            b=s.encode("utf-8");self.assertEqual(a.invoke(["decode",hex(int.from_bytes(b"\1"+b,"big"))]),b)
        # G's command-line decode is UTF-8 text, not arbitrary output bytes.
        for z in ("0x2","0x1ff","-1"):
            with self.assertRaises(subprocess.CalledProcessError):a.invoke(["decode",z])
    def test_mark_not_primality(self):
        for p in (4,6,8,9,12):
            self.assertEqual(a.invoke(["mark",str(p),"0"]).strip(),str(p).encode())
        for args in [["mark","1","0"],["mark","7","3"]]:
            with self.assertRaises(subprocess.CalledProcessError):a.invoke(args)
    def test_direct_differential(self):
        for q,h,t,r,n in samples(128):self.assertEqual(raw(q,h,t,r,n),ref(q,h,t,r,n))
        print("128 independent exact raw G transition cases")
    def test_signed_resume(self):
        rng=random.Random(42)
        for q,h,t,r,n in samples(96):
            s=a.initial(q,h,t,r,n)
            while not s.halted and s.remaining:
                s=a.advance(s,r,min(s.remaining,rng.randrange(1,6)))
                c=a.checkpoint(s,r);s=a.restore(json.loads(a.canonical(c)),c["sha256"],r)
            expected=semantic(ref(q,h,t,r,n))
            self.assertEqual((s.q,s.h,s.cells,s.halted),expected)
        print("96 signed sparse semantic resume cases vs independent direct model")
    def test_negative_and_zero_counterexample(self):
        r=[[0,0,0,1,-1],[0,1,0,0,1]]
        z=raw(0,-2,[0,1],r,5)
        s=a.initial(0,-2,[0,1],r,5)
        for _ in range(5):
            if not s.halted:s=a.advance(s,r,1)
        self.assertEqual((s.q,s.h,s.cells,s.halted),semantic(z))
        self.assertTrue(any(i<0 for i,v in z[2]))
        self.assertEqual(a.pack(a.initial(0,0,[0,0,1,0],r))[0],2)
        # Same tape read behavior, but the raw explicit-zero representation differs.
        x=raw(0,0,[0,0,1,0],[],0)
        y=raw(0,-2,[1],[],0)
        self.assertNotEqual(x[2],[[i+2,v] for i,v in y[2]])
        self.assertEqual(semantic(x)[2],tuple((i+2,v) for i,v in semantic(y)[2]))
    def test_sparse_capacity(self):
        r=[[0,0,0,1,1],[0,1,0,1,1]]
        s=a.advance(a.initial(0,5000,[1],r,3),r,1)
        self.assertEqual(s.cells,((0,1),(5000,1)))
        c=a.checkpoint(s,r);self.assertEqual(a.restore(c,c["sha256"],r),s)
        with self.assertRaisesRegex(a.Rejected,"RESUME_BLOCKED"):a.advance(s,r,1)
        self.assertEqual(s.remaining,2)
    def test_budget_stop_checkpoint(self):
        r=[[0,0,0,0,-1]]
        s=a.initial(0,0,[],r,3)
        with self.assertRaises(a.Rejected):a.advance(s,r,4)
        s=a.advance(s,r,2);self.assertEqual(s.remaining,1)
        c=a.checkpoint(s,r);alter=copy.deepcopy(c);alter["payload"]["state"]["remaining"]=3
        with self.assertRaises(a.Rejected):a.restore(alter,c["sha256"],r)
        with self.assertRaises(a.Rejected):a.restore(c,c["sha256"],[])
        stopped=a.stop(s,r);self.assertTrue(stopped.stopped)
        with self.assertRaises(a.Rejected):a.advance(stopped,r,1)
        self.assertTrue(a.restore(c,c["sha256"],r,stop_latched=True).stopped)
        with self.assertRaises(a.Rejected):a.advance(s,r,1,stop_latched=True)
        s=a.advance(s,r,1);self.assertEqual(s.remaining,0)
        with self.assertRaises(a.Rejected):a.advance(s,r,1)
    def test_invalid_rules(self):
        for r in ([[0,0,0,0,2]],[[0,0,0,0,0]]*2,[[True,0,0,0,0]]):
            with self.assertRaises(a.Rejected):a.initial(0,0,[],r)
        for case in ([0,0,[],[],100001],[0,0,[],[],True],[0,0,[True],[],0],[0,0,[],[[0,0,0,0,1]]*2,0]):
            with self.assertRaises(subprocess.CalledProcessError):a.invoke(["run",a.canonical(case).decode()])
if __name__=="__main__":unittest.main()
