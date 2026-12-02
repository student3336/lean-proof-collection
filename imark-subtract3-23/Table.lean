import IMark323
namespace IMark323

def packed : Array Nat := #[
  0x131502531601501502501a1291190250,
  0x22501a02521502901631911a02521622,
  0x1601501602901a119119025016019015,
  0x501522111a1191190250162213150253,
  0x2901632531502521621131602521602,
  0x1601911a02521621111912911a015016,
  0x91190252160190152250160252150290,
  0x2521602501522501601501602501a12,
  0x1601901622501a015215029016215315,
  0x13150253160150150290163291190250,
  0x22501602501502501a11911a02521621,
  0x1a015216029016015315025016015016,
  0x50152213163191190250162211191291,
  0x2901a12911902501621131602521602,
  0x1621531602521621131502911a015015,
  0x531502501621131522531a0253152213,
  0x2501622131502521601501602501602,
  0x1621131632521601501522111a11911a,
  0x111912911a0150150290163253150252,
  0x22501602521502901601911a02521622,
  0x1601501602501a119119025016019016,
  0x53152213163191190252162213150253,
  0x2901602911902521621131622531a01,
  0x1a11911a02501621111912911a015216,
  0x531502521601901532501a0250150290,
  0x2521602501522501a01501602901632,
  0x16019016225016015215029016019119,
  0x131502531601501502501a1291190252,
  0x22501a02521502901631531602521622,
  0x16015016029016319119025016019016,
  0x501502501a1191190250160290153250,
  0x2901632911902521601501622501602,
  0x1601911a02521621131532911a015215,
  0x911902521601901522501a0252150290,
  0x2901a11
]

def table (n : Nat) : Color :=
  ⟨((packed[n/64]?.getD 0) >>> (2*(n%64))) % 4, by omega⟩

def validBlock (b : Nat) : Bool :=
  (List.range (min 64 (2188-64*b))).all fun x =>
    let p := 64*b+x
    table (p+3) == mex (table p :: fs table (p+3))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block0 : validBlock 0 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block1 : validBlock 1 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block2 : validBlock 2 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block3 : validBlock 3 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block4 : validBlock 4 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block5 : validBlock 5 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block6 : validBlock 6 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block7 : validBlock 7 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block8 : validBlock 8 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block9 : validBlock 9 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block10 : validBlock 10 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block11 : validBlock 11 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block12 : validBlock 12 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block13 : validBlock 13 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block14 : validBlock 14 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block15 : validBlock 15 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block16 : validBlock 16 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block17 : validBlock 17 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block18 : validBlock 18 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block19 : validBlock 19 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block20 : validBlock 20 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block21 : validBlock 21 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block22 : validBlock 22 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block23 : validBlock 23 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block24 : validBlock 24 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block25 : validBlock 25 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block26 : validBlock 26 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block27 : validBlock 27 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block28 : validBlock 28 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block29 : validBlock 29 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block30 : validBlock 30 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block31 : validBlock 31 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block32 : validBlock 32 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block33 : validBlock 33 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block34 : validBlock 34 = true := by decide +kernel

theorem valid_all : (List.range 35).all validBlock = true := by
  rw [show List.range 35 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] by decide]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    block0, block1, block2, block3, block4, block5, block6,
    block7, block8, block9, block10, block11, block12, block13,
    block14, block15, block16, block17, block18, block19, block20,
    block21, block22, block23, block24, block25, block26, block27,
    block28, block29, block30, block31, block32, block33, block34]
end IMark323
