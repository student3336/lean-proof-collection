import WallWitness

namespace LeaperWall

def smallTableWord : Nat → Nat
  | 0 => 0x1bbbbbbbbbbbbbb
  | 1 => 0x44444444444444
  | _ => 0

def smallTable (i j : Nat) : Nat := (smallTableWord i >>> (2*j)) % 4

def largeTableFalseWord : Nat → Nat
  | 0 => 0x2366666666666666
  | 1 => 0x7633333333333331
  | 2 => 0x219999999999999b
  | 3 => 0x18ccccccccccccc4
  | 4 => 0xd999999999999bb
  | 5 => 0x18cccccccccccc44
  | 6 => 0xd99999999999bbb
  | 7 => 0x18ccccccccccc444
  | 8 => 0xd9999999999bbbb
  | 9 => 0x18cccccccccc4444
  | 10 => 0xd999999999bbbbb
  | 11 => 0x18ccccccccc44444
  | 12 => 0xd99999999bbbbbb
  | 13 => 0x18cccccccc444444
  | 14 => 0xd9999999bbbbbbb
  | 15 => 0x18ccccccc4444444
  | 16 => 0xd999999bbbbbbbb
  | 17 => 0x18cccccc44444444
  | 18 => 0xd99999bbbbbbbbb
  | 19 => 0x18ccccc444444444
  | 20 => 0xd9999bbbbbbbbbb
  | 21 => 0x18cccc4444444444
  | 22 => 0xd999bbbbbbbbbbb
  | 23 => 0x18ccc44444444444
  | 24 => 0xd99bbbbbbbbbbbb
  | 25 => 0x18cc444444444444
  | 26 => 0xd9bbbbbbbbbbbbb
  | 27 => 0x18c4444444444444
  | 28 => 0xdbbbbbbbbbbbbbb
  | 29 => 0x1844444444444444
  | 30 => 0x6eeeeeeeeeeeeee
  | 31 => 0x111111111111111
  | _ => 0

def largeTableFalse (i j : Nat) : Nat := (largeTableFalseWord i >>> (2*j)) % 4

def largeTableTrueWord : Nat → Nat
  | 0 => 0x2366666666666666
  | 1 => 0x7633333333333331
  | 2 => 0x219999999999999b
  | 3 => 0x18ccccccccccccc4
  | 4 => 0xd999999999999bb
  | 5 => 0x18cccccccccccc44
  | 6 => 0xd99999999999bbb
  | 7 => 0x18ccccccccccc444
  | 8 => 0xd9999999999bbbb
  | 9 => 0x18cccccccccc4444
  | 10 => 0xd999999999bbbbb
  | 11 => 0x18ccccccccc44444
  | 12 => 0xd99999999bbbbbb
  | 13 => 0x18cccccccc444444
  | 14 => 0xd9999999bbbbbbb
  | 15 => 0x18ccccccc4444444
  | 16 => 0xd999999bbbbbbbb
  | 17 => 0x18cccccc44444444
  | 18 => 0xd99999bbbbbbbbb
  | 19 => 0x18ccccc444444444
  | 20 => 0xd9999bbbbbbbbbb
  | 21 => 0x18cccc4444444444
  | 22 => 0xd999bbbbbbbbbbb
  | 23 => 0x18ccc44444444444
  | 24 => 0xd99bbbbbbbbbbbb
  | 25 => 0x18cc444444444444
  | 26 => 0xd9bbbbbbbbbbbbb
  | 27 => 0x18c4444444444444
  | 28 => 0xdbbbbbbbbbbbbbb
  | 29 => 0x1844444444444444
  | 30 => 0x6eeeeeeeeeeeeee
  | 31 => 0x111111111111111
  | 32 => 0x0
  | _ => 0

def largeTableTrue (i j : Nat) : Nat := (largeTableTrueWord i >>> (2*j)) % 4

end LeaperWall
