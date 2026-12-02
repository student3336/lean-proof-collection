// Generate candidates only. Lean checks each cell's recurrence.
const fs = require("node:fs");
const states = {
  smallTable: [29,28],
  largeTableFalse: [31,31,31,...Array(28).fill(30),29],
  largeTableTrue: [31,31,31,...Array(28).fill(30),29,0],
};
let src = "import WallWitness\n\nnamespace LeaperWall\n\n";
for (const [name, high] of Object.entries(states)) {
  const cells = high.map((n) => Array(n+1));
  for (let i=high.length-1;i>=0;--i) for(let j=high[i];j>=0;--j) {
    const options=[cells[i+1]?.[j],cells[i]?.[j+1],cells[i+1]?.[j+1]];
    cells[i][j] = [0,1,2,3].find(v=>!options.includes(v));
  }
  src += "def "+name+"Word : Nat → Nat\n";
  for (let i=0;i<high.length;i++) {
    const word=cells[i].reduce((acc,v,j)=>acc+(BigInt(v)<<(BigInt(2*j))),0n);
    src += "  | "+i+" => 0x"+word.toString(16)+"\n";
  }
  src += "  | _ => 0\n\n";
  src += "def "+name+" (i j : Nat) : Nat := ("+name+"Word i >>> (2*j)) % 4\n\n";
}
src += "end LeaperWall\n";
fs.writeFileSync("WallData.lean",src);
