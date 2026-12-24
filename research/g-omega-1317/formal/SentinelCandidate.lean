import Std

namespace GOmegaSentinel
abbrev Byte := Fin 256

-- Least-significant byte first, with leading sentinel 1.
def encodeRev : List Byte → Nat
  | [] => 1
  | b :: bs => 256 * encodeRev bs + b.val

theorem encodeRev_pos (bs : List Byte) : 0 < encodeRev bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => simp only [encodeRev]; omega

def decodeRev (n : Nat) : Option (List Byte) :=
  if n = 1 then some [] else
  if h : n < 256 then none else
  let b : Byte := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
  (decodeRev (n / 256)).map (b :: ·)
termination_by n
decreasing_by omega

theorem decodeRev_encodeRev (bs : List Byte) :
    decodeRev (encodeRev bs) = some bs := by
  induction bs with
  | nil => rw [encodeRev, decodeRev]; simp
  | cons b bs ih =>
    have hp := encodeRev_pos bs
    have hb := b.isLt
    have hneq : 256 * encodeRev bs + b.val ≠ 1 := by omega
    have hge : ¬ 256 * encodeRev bs + b.val < 256 := by omega
    have q : (256 * encodeRev bs + b.val) / 256 = encodeRev bs := by omega
    have r : (256 * encodeRev bs + b.val) % 256 = b.val := by omega
    rw [encodeRev, decodeRev]
    simp only [if_neg hneq, dif_neg hge, q, ih, Option.map_some]
    have eqb : (⟨(256 * encodeRev bs + b.val) % 256, Nat.mod_lt _ (by decide)⟩ : Byte) = b := Fin.ext r
    rw [eqb]
    rfl

def encode (bs : List Byte) : Nat := encodeRev bs.reverse
def decode (n : Nat) : Option (List Byte) := (decodeRev n).map List.reverse

theorem encode_empty : encode [] = 1 := rfl

theorem encode_append (bs : List Byte) (b : Byte) :
    encode (bs ++ [b]) = 256 * encode bs + b.val := by
  simp [encode, List.reverse_append, encodeRev]

theorem decode_encode (bs : List Byte) : decode (encode bs) = some bs := by
  simp [decode, encode, decodeRev_encodeRev]

theorem encode_injective : ∀ a b : List Byte, encode a = encode b → a = b := by
  intro a b h
  have h' := congrArg decode h
  simpa [decode_encode] using h'

#print axioms encodeRev_pos
#print axioms decodeRev_encodeRev
#print axioms decode_encode
#print axioms encode_injective
#print axioms encode_empty
#print axioms encode_append
end GOmegaSentinel

-- Concrete cross-check vectors; proof above is not bounded by these examples.
#eval GOmegaSentinel.encode []
#eval GOmegaSentinel.encode [0, 0, 97]
#eval GOmegaSentinel.encode [255, 0, 1, 128]
#eval GOmegaSentinel.encode [229, 174, 135, 229, 174, 153]
