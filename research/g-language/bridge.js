// Independent candidate interpreter of G-IR (not used by the G execution path).
// Pure bounded computation; only explicit standard input/output.
"use strict";
let data="";
process.stdin.on("data",c=>{data+=c;if(data.length>1000000)process.exit(2);});
process.stdin.on("end",()=>{
  function check(b){if(!b)throw Error("invalid bounded IR");}
  function execute(ir,inputs){
    check(ir.schema===1 && Number.isInteger(ir.bits) && ir.bits>=2 && ir.bits<=4);
    const m=2**ir.bits, slots=ir.slots, code=ir.code;
    check(Array.isArray(slots)&&slots.length<=64&&Array.isArray(code)&&code.length<=64);
    const tape=slots.map(([k,v])=>{check(["int","bool"].includes(k)&&Number.isInteger(v)&&v>=0&&v<m);return v;});
    const idx=i=>{check(Number.isInteger(i)&&i>=0&&i<tape.length);return i;};
    check(Object.keys(inputs).sort().join(",")===Object.keys(ir.inputs).sort().join(","));
    for(const [k,i] of Object.entries(ir.inputs)){
      let v=inputs[k];check(slots[idx(i)][0]==="bool"?typeof v==="boolean":Number.isInteger(v)&&v>=0&&v<m);tape[i]=Number(v);
    }
    function arithmetic(o,a,b){
      switch(o){
        case "add": return (a+b)%m;
        case "sub": return (a-b+m)%m;
        case "mul": return (a*b)%m;
        case "div": if(b===0)throw Error("division by zero");return Math.floor(a/b);
        case "mod": if(b===0)throw Error("division by zero");return a%b;
        case "eq": return Number(a===b);case "ne": return Number(a!==b);
        case "lt": return Number(a<b);case "le": return Number(a<=b);
        case "gt": return Number(a>b);case "ge": return Number(a>=b);
        default: throw Error("unknown operation");
      }
    }
    let pc=0,n=0;
    while(pc!==code.length){
      check(Number.isInteger(pc)&&pc>=0&&pc<code.length&&++n<=64);
      const [op,...r]=code[pc];
      if(op==="bin"){tape[idx(r[3])]=arithmetic(r[0],tape[idx(r[1])],tape[idx(r[2])]);pc++;}
      else if(op==="copy"){tape[idx(r[1])]=tape[idx(r[0])];pc++;}
      else if(op==="branch"){check([0,1].includes(tape[idx(r[0])]));pc=tape[r[0]]===1?r[1]:r[2];}
      else if(op==="jump")pc=r[0];else throw Error("unknown instruction");
    }
    return ir.outputs.map(i=>slots[idx(i)][0]==="bool"?Boolean(tape[i]):tape[i]);
  }
  const jobs=JSON.parse(data);check(Array.isArray(jobs)&&jobs.length<=1000);
  console.log(JSON.stringify(jobs.map(({ir,input})=>{try{return {output:execute(ir,input)}}catch(e){return {error:e.message}}})));
});
