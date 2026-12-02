"""Generate the small lookup certificate; Lean independently checks each recurrence."""
from pathlib import Path
N = 2190
g = [0] * (N + 1)
for n in range(1, N + 1):
    legal = {g[n//d] for d in (2, 3) if n % d == 0}
    if n >= 3:
        legal.add(g[n-3])
    g[n] = next(c for c in range(4) if c not in legal)
words = [hex(sum(x << (2*j) for j, x in enumerate(g[i:i+64])))
         for i in range(0, N+1, 64)]
p = Path(__file__).with_name("Table.lean")
with p.open("w") as f:
    print("import IMark323\nnamespace IMark323\n", file=f)
    print("def packed : Array Nat := #[\n  "+",\n  ".join(words)+"\n]", file=f)
    print("""
def table (n : Nat) : Color :=
  ⟨((packed[n/64]?.getD 0) >>> (2*(n%64))) % 4, by omega⟩

def validBlock (b : Nat) : Bool :=
  (List.range (min 64 (2188-64*b))).all fun x =>
    let p := 64*b+x
    table (p+3) == mex (table p :: fs table (p+3))
""", file=f)
    for i in range(len(words)):
        print(f"""set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block{i} : validBlock {i} = true := by decide +kernel""", file=f)
    blocks = ",\n    ".join(", ".join(f"block{j}" for j in range(i,min(i+7,len(words))))
                             for i in range(0,len(words),7))
    print(f"""
theorem valid_all : (List.range {len(words)}).all validBlock = true := by
  rw [show List.range {len(words)} = {list(range(len(words)))} by decide]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    {blocks}]
end IMark323""", file=f)
