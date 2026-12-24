import pathlib,sys,unittest,subprocess,json,operator,itertools,copy,random
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]))
import gl
ROOT=pathlib.Path(__file__).resolve().parents[1]
class Tests(unittest.TestCase):
    def test_core(self):
        p=gl.locate();self.assertEqual(p.read_bytes(),subprocess.check_output(["sh",str(p),"quine"]))
        self.assertEqual(p.read_bytes(),subprocess.check_output(["bash",str(p),"quine"]))
    def test_operations_actual_g_and_js(self):
        jobs=[];expected=[]
        ops={"+":operator.add,"-":operator.sub,"*":operator.mul,"//":operator.floordiv,"%":operator.mod,"==":operator.eq,"!=":operator.ne,"<":operator.lt,"<=":operator.le,">":operator.gt,">=":operator.ge}
        for sym,op in ops.items():
            p=gl.compile_source("x: int = input()\ny: int = input()\nprint(x "+sym+" y)\n",3)
            for a,b in itertools.product(range(8),repeat=2):
                inp={"x":a,"y":b};jobs.append({"ir":p["ir"],"input":inp})
                s=gl.step(p,gl.initial(p,inp),100000)
                if sym in ("//","%") and b==0:
                    self.assertEqual(s["q"],p["error"])
                    with self.assertRaises(gl.Rejected):gl.output(p,s)
                    expected.append({"error":"division by zero"})
                else:
                    v=op(a,b);v=v if type(v)==bool else v%8
                    self.assertEqual(gl.output(p,s),[v])
                    expected.append({"output":[v]})
        actual=json.loads(subprocess.check_output(["node",str(ROOT/"bridge.js")],input=gl.canon(jobs),timeout=10))
        self.assertEqual(actual,expected)
        print("704 G runtime cases and 704 independent Node IR comparisons, including 16 zero divisors")
    def test_u4_add(self):
        p=gl.compile_source((ROOT/"examples/add.gl").read_text(),4)
        for a,b in itertools.product(range(16),repeat=2):
            s=gl.step(p,gl.initial(p,{"x":a,"y":b}),100000)
            self.assertEqual(gl.output(p,s),[(a+b)%16])
        print("256 actual G u4 additions")
    def test_program(self):
        src=(ROOT/"examples/program.gl").read_text();p=gl.compile_source(src,3)
        for a,b in itertools.product(range(8),(False,True)):
            s=gl.step(p,gl.initial(p,{"x":a,"flag":b}),100000)
            self.assertEqual(gl.output(p,s),[(a+(1 if b else -1)+2)%8])
        self.assertEqual(len(p["rules"]),1938)
        print("16 full source -> AST -> typed IR -> G transition -> G run cases")
    def test_resume(self):
        p=gl.compile_source((ROOT/"examples/program.gl").read_text(),3)
        s=gl.initial(p,{"x":3,"flag":False});orig=gl.step(p,s,100000)
        count=0
        while not s["halted"] and count<1000:
            s=gl.step(p,s,1);c=gl.checkpoint(s);s=gl.restore(p,c,c["digest"]);count+=1
        self.assertTrue(s["halted"]);self.assertLess(count,1000)
        self.assertEqual({k:s[k] for k in ("q","h","t","halted")},{k:orig[k] for k in ("q","h","t","halted")})
        self.assertEqual(s["remaining"],100000-count)
        print("G one-transition checkpoint/resume:",count,"calls; identical final configuration")
        c=gl.checkpoint(s);fake=copy.deepcopy(c);fake["state"]["remaining"]=100000
        with self.assertRaises(gl.Rejected):gl.restore(p,fake,c["digest"])
        with self.assertRaises(gl.Rejected):gl.restore(p,gl.checkpoint(fake["state"]),c["digest"])
        with self.assertRaises(gl.Rejected):gl.step(p,s,1)
        with self.assertRaises(gl.Rejected):gl.step(p,gl.initial(p,{"x":3,"flag":True}),100001)
    def test_encoding(self):
        p=gl.compile_source((ROOT/"examples/program.gl").read_text())
        self.assertEqual(gl.decode_ir(gl.encode_ir(p["ir"])),p["ir"])
    def test_boolean_type(self):
        s="a: bool = input()\nb: bool = input()\nprint(a == b)"
        self.assertEqual(gl.run(s,{"a":True,"b":False})[0],[False])
        with self.assertRaises(gl.Rejected):gl.run(s,{"a":1,"b":False})
    def test_reject(self):
        bad=["import os\nprint(0)","while True:\n print(1)","print(open('x'))","print(8)","print(1+True)","x: int = True\nprint(x)","for _ in range(5):\n x=1\nprint(0)","if 1:\n x=1\nprint(0)","def f(x:int)->int:\n return f(x)\nprint(f(1))","print(1); print(1,2)","print(x)"]
        for s in bad:
            with self.assertRaises((gl.Rejected,SyntaxError)):gl.compile_source(s)
        with self.assertRaises(gl.Rejected):gl.compile_source((ROOT/"examples/program.gl").read_text(),4)
        bomb="x: int = 0\n"+"".join("    "*i+"for _ in range(4):\n" for i in range(8))+"    "*8+"x=x\nprint(x)"
        with self.assertRaisesRegex(gl.Rejected,"compile work bound"):gl.compile_source(bomb)
    def test_shell_transition(self):
        p=gl.compile_source((ROOT/"examples/add.gl").read_text(),4)
        arg=gl.canon([0,0,gl.initial(p,{"x":9,"y":5})["t"],p["rules"],100000]).decode()
        outputs=[subprocess.check_output([sh,str(gl.locate()),"run",arg],timeout=5) for sh in ("sh","bash","dash")]
        self.assertEqual(outputs[0],outputs[1]);self.assertEqual(outputs[1],outputs[2])
        print("sh / bash / dash exact G run output")
    def test_no_host_runtime_arithmetic(self):
        p=gl.compile_source((ROOT/"examples/add.gl").read_text())
        prior=gl.table
        def blocked(*a):raise AssertionError("host arithmetic called at runtime")
        gl.table=blocked
        try:
            self.assertEqual(gl.output(p,gl.step(p,gl.initial(p,{"x":7,"y":2}),100000)),[1])
        finally:gl.table=prior
if __name__=="__main__":unittest.main()
