/-!
# Zero-Mathlib Pure-Kernel Computational Core (`RamseyK7.KernelCore`)

Contains ONLY pure Lean 4 `Init` definitions (ZERO Mathlib imports!) with:
- strict call-by-value sharing (`bindNat`, `bindBool`, `bindFin`),
- branchless GMP packed-table O(1) adjacency masks (`blueLoPacked`, `blueHiPacked`, `c5Packed`,
  `w0Packed`, `fcPacked`, `pabcPacked`, `orientBetaPacked`),
- raw-`Nat` flattened-word automorphism evaluators (`applyBasePrimN`, `applyRedWPrimN`, `applyWordN`),
- mask-based Kronecker-packed leaf evaluator (`evalLeaf2VarN`),
- hierarchical certificate evaluators (`evalTreeCertN`, `evalL2ChunkN`, `evalO10TreeN`).

Every `Cert*.lean` module imports ONLY `RamseyK7.KernelCore`, giving < 0.3s import latency and
pure-kernel `rfl` verification with ZERO `native_decide` and ZERO extra axioms.
-/

namespace RamseyK7

set_option exponentiation.threshold 4096

/-! ### Part 0: Strict Evaluation Binders for Pure-Kernel Call-by-Value Sharing -/

@[inline] def bindNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

@[inline] def bindBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with
  | false => k false
  | true => k true

@[inline] def bindFin {n : Nat} {α : Type} (x : Fin n) (k : Fin n → α) : α :=
  match x with
  | ⟨0, hv⟩ => k ⟨0, hv⟩
  | ⟨m + 1, hv⟩ => k ⟨m + 1, hv⟩

/-! ### Part 1: 1024-bit & 2048-bit SWAR Popcount and Bit Extraction -/

def mask256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mask1024 : Nat :=
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def swarM1 : Nat :=
  0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
def swarM2 : Nat :=
  0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
def swarM4 : Nat :=
  0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def swarM8 : Nat :=
  0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
def swarM16 : Nat :=
  0x0001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001

def pop1024 (x : Nat) : Nat :=
  bindNat x fun x0 =>
  if x0 == 0 then 0
  else
    bindNat ((x0 &&& swarM1) + ((x0 >>> 1) &&& swarM1)) fun x1 =>
    bindNat ((x1 &&& swarM2) + ((x1 >>> 2) &&& swarM2)) fun x2 =>
    bindNat ((x2 &&& swarM4) + ((x2 >>> 4) &&& swarM4)) fun x3 =>
    bindNat ((x3 &&& swarM8) + ((x3 >>> 8) &&& swarM8)) fun x4 =>
    ((x4 * swarM16) >>> 1008) &&& 0xffff

def pop2048 (x : Nat) : Nat :=
  bindNat x fun x0 =>
  if x0 == 0 then 0
  else pop1024 (x0 &&& mask1024) + pop1024 (x0 >>> 1024)

def extractByteN (base w : Nat) (acc : List Nat) : List Nat :=
  let acc := if (w &&& 128) != 0 then (base + 7) :: acc else acc
  let acc := if (w &&& 64) != 0 then (base + 6) :: acc else acc
  let acc := if (w &&& 32) != 0 then (base + 5) :: acc else acc
  let acc := if (w &&& 16) != 0 then (base + 4) :: acc else acc
  let acc := if (w &&& 8) != 0 then (base + 3) :: acc else acc
  let acc := if (w &&& 4) != 0 then (base + 2) :: acc else acc
  let acc := if (w &&& 2) != 0 then (base + 1) :: acc else acc
  if (w &&& 1) != 0 then base :: acc else acc

def extractChunk64N (base : Nat) (w : Nat) (acc : List Nat) : List Nat :=
  let rec go (k : Nat) (cur : Nat) (a : List Nat) : List Nat :=
    match k with
    | 0 => a
    | k' + 1 =>
      bindNat cur fun c0 =>
      if c0 == 0 then a
      else
        bindNat (c0 &&& 255) fun b =>
        let a' := if b == 0 then a else extractByteN (base + (7 - k') * 8) b a
        go k' (c0 >>> 8) a'
  go 8 w acc

def extractMask2048N (m : Nat) : List Nat :=
  let rec go (blk : Nat) (cur : Nat) (acc : List Nat) : List Nat :=
    match blk with
    | 0 => acc
    | b' + 1 =>
      bindNat cur fun c0 =>
      if c0 == 0 then acc
      else
        bindNat (c0 &&& 0xffffffffffffffff) fun w =>
        let acc' := if w == 0 then acc else extractChunk64N ((31 - b') * 64) w acc
        go b' (c0 >>> 64) acc'
  go 32 m []

/-! ### Part 2: `VO^-(10,2) + F + W` Geometry and 2048-Vertex Edge Types -/

@[inline] def bit10 (z : Fin 1024) (i : Nat) : Bool := z.val.testBit i

def xor10 (x y : Fin 1024) : Fin 1024 :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 10) x.isLt y.isLt⟩

def Q10N (z : Nat) : Bool :=
  xor (z.testBit 0 && z.testBit 1)
  (xor (z.testBit 2 && z.testBit 3)
  (xor (z.testBit 4 && z.testBit 5)
  (xor (z.testBit 6 && z.testBit 7)
       (z.testBit 8 || z.testBit 9))))

def Q10 (z : Fin 1024) : Bool := Q10N z.val

def B10N (x y : Nat) : Bool :=
  xor ((x.testBit 0 && y.testBit 1) != (x.testBit 1 && y.testBit 0))
  (xor ((x.testBit 2 && y.testBit 3) != (x.testBit 3 && y.testBit 2))
  (xor ((x.testBit 4 && y.testBit 5) != (x.testBit 5 && y.testBit 4))
  (xor ((x.testBit 6 && y.testBit 7) != (x.testBit 7 && y.testBit 6))
       ((x.testBit 8 && y.testBit 9) != (x.testBit 9 && y.testBit 8)))))

def B10 (x y : Fin 1024) : Bool := B10N x.val y.val

def inFN (z : Nat) : Bool :=
  let e0 := z.testBit 0 == z.testBit 1
  let e1 := z.testBit 2 == z.testBit 3
  let e2 := z.testBit 4 == z.testBit 5
  let e3 := z.testBit 6 == z.testBit 7
  let n2odd := xor (z.testBit 0 && z.testBit 1) (xor (z.testBit 2 && z.testBit 3)
               (xor (z.testBit 4 && z.testBit 5) (z.testBit 6 && z.testBit 7)))
  (z.testBit 8 && e0 && e1 && e2 && e3 && !n2odd) ||
  (!z.testBit 8 && z.testBit 9 && !e0 && !e1 && !e2 && !e3)

def inF (z : Fin 1024) : Bool := inFN z.val

def inWN (z : Nat) : Bool :=
  if z == 0 then false
  else
    let e0 := z.testBit 0 == z.testBit 1
    let e1 := z.testBit 2 == z.testBit 3
    let e2 := z.testBit 4 == z.testBit 5
    let e3 := z.testBit 6 == z.testBit 7
    let n2odd := xor (z.testBit 0 && z.testBit 1) (xor (z.testBit 2 && z.testBit 3)
                 (xor (z.testBit 4 && z.testBit 5) (z.testBit 6 && z.testBit 7)))
    !z.testBit 8 && !z.testBit 9 && e0 && e1 && e2 && e3 && !n2odd

def inW (z : Fin 1024) : Bool := inWN z.val
def inW0 (z : Fin 1024) : Bool := (z.val == 0) || inW z

@[inline] def part10N (z : Nat) : Bool :=
  xor (z.testBit 0) (xor (z.testBit 1) (z.testBit 8))
def part10 (z : Fin 1024) : Bool := part10N z.val

def FList : List (Fin 1024) :=
  [256, 271, 307, 316, 451, 460, 496, 511,
   597, 598, 601, 602, 613, 614, 617, 618,
   661, 662, 665, 666, 677, 678, 681, 682,
   768, 783, 819, 828, 963, 972, 1008, 1023]
def WList : List (Fin 1024) := [15, 51, 60, 195, 204, 240, 255]
def W0List : List (Fin 1024) := 0 :: WList
def WBasis : List (Fin 1024) := [15, 51, 195]

def pack7 (b0 b1 b2 b3 b4 b5 b6 : Bool) : Nat :=
  (if b0 then 1 else 0) + 2 * ((if b1 then 1 else 0) + 2 * ((if b2 then 1 else 0) +
  2 * ((if b3 then 1 else 0) + 2 * ((if b4 then 1 else 0) + 2 * ((if b5 then 1 else 0) +
  2 * (if b6 then 1 else 0))))))

theorem pack7_lt (b0 b1 b2 b3 b4 b5 b6 : Bool) : pack7 b0 b1 b2 b3 b4 b5 b6 < 128 := by
  unfold pack7
  have h : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
  have h0 := h b0; have h1 := h b1; have h2 := h b2; have h3 := h b3
  have h4 := h b4; have h5 := h b5; have h6 := h b6
  omega

def cidOfN (x : Nat) : Nat :=
  pack7 (xor (x.testBit 0) (x.testBit 1)) (xor (x.testBit 2) (x.testBit 3))
        (xor (x.testBit 4) (x.testBit 5)) (xor (x.testBit 6) (x.testBit 7))
        (xor (x.testBit 0) (xor (x.testBit 2) (xor (x.testBit 4) (x.testBit 6))))
        (x.testBit 8) (x.testBit 9)

def cidOf (x : Fin 1024) : Fin 128 :=
  ⟨cidOfN x.val, pack7_lt _ _ _ _ _ _ _⟩

@[inline] def featAN (z : Nat) : Bool :=
  xor (z.testBit 1) (xor (z.testBit 3) (xor (z.testBit 5) (z.testBit 7)))
@[inline] def featBN (z : Nat) : Bool := z.testBit 8
@[inline] def featCN (z : Nat) : Bool := z.testBit 9
@[inline] def featA (z : Fin 1024) : Bool := featAN z.val
@[inline] def featB (z : Fin 1024) : Bool := featBN z.val
@[inline] def featC (z : Fin 1024) : Bool := featCN z.val

def betaK3N (x y : Nat) : Bool :=
  xor (featAN x && featAN y)
  (xor (featAN x && featBN y)
  (xor (featBN x && featBN y)
  (xor (featBN x && featCN y)
       (featCN x && featCN y))))
def betaK3 (x y : Fin 1024) : Bool := betaK3N x.val y.val

@[inline] def layer2048 (u : Fin 2048) : Bool := decide (1024 ≤ u.val)
@[inline] def base2048 (u : Fin 2048) : Fin 1024 := ⟨u.val % 1024, Nat.mod_lt _ (by decide)⟩
@[inline] def mk2048 (a : Bool) (x : Fin 1024) : Fin 2048 :=
  ⟨(if a then 1024 else 0) + x.val, by cases a <;> simp <;> omega⟩
@[inline] def orientBeta (x y : Fin 1024) : Bool :=
  if !part10 x then betaK3 x y else betaK3 y x

def edgeTypeRed (u v : Fin 2048) : Nat :=
  let x := base2048 u; let y := base2048 v; let z := xor10 x y
  let diff := (layer2048 u != layer2048 v)
  if inF z then (if diff == orientBeta x y then 2 else 0)
  else if inW z then (if diff then 3 else 1)
  else if !Q10 z then 1
  else 0

def edgeTypeBlue (u v : Fin 2048) : Nat :=
  match edgeTypeRed u v with
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | _ => 3

def edgeTypeRedNoF (u v : Fin 2048) : Nat :=
  if edgeTypeRed u v == 2 then 0 else edgeTypeRed u v

/-! ### Part 3: Branchless O(1) Packed-GMP Adjacency Masks -/

def maskQ0 : Nat := 0x7888877787778777877778887888788887777888788878888777788878887888788887778777877787777888788878888777788878887888877778887888788878888777877787778777788878887888877778887888788887777888788878888777788878887888788887778777877778888777877787777888877787778777
def blueLoPacked : Nat := 0xeee1111eeee1eee1111eeee1111e111e111eeee1111e111e111eeee1111e111eeee1111eeee1eee1111eeee1111e111e111eeee1111e111e111eeee1111e111eeee1111eeee1eee1111eeee1111e111e111eeee1111e111e111eeee1111e111e111eeee1111e111eeee1111eeee1eee1eee1111eeee1eee1eee1111eeee1eee1222dddd2222d222dddd2222dddd2ddd2ddd2222dddd2ddd2ddd2222dddd2ddd2222dddd2222d222dddd2222dddd2ddd2ddd2222dddd2ddd2ddd2222dddd2ddd2222dddd2222d222dddd2222dddd2ddd2ddd2222dddd2ddd2ddd2222dddd2ddd2ddd2222dddd2ddd2222dddd2222d222d222dddd2222d222d222dddd2222d222d444bbbb4444b444bbbb4444bbbb4bbb4bbb4444bbbb4bbb4bbb4444bbbb4bbb4444bbbb4444b444bbbb4444bbbb4bbb4bbb4444bbbb4bbb4bbb4444bbbb4bbb4444bbbb4444b444bbbb4444bbbb4bbb4bbb4444bbbb4bbb4bbb4444bbbb4bbb4bbb4444bbbb4bbb4444bbbb4444b444b444bbbb4444b444b444bbbb4444b444b888777788887888777788887777877787778888777787778777888877778777888877778888788877778888777787778777888877778777877788887777877788887777888878887777888877778777877788887777877787778888777787778777888877778777888877778888788878887777888878887888777788887888711e1ee1e11e111e1ee1e11e1ee1eee1eee1e11e1ee1eee1eee1e11e1ee1eee1e11e1ee1e11e111e1ee1e11e1ee1eee1eee1e11e1ee1eee1eee1e11e1ee1eee1e11e1ee1e11e111e1ee1e11e1ee1eee1eee1e11e1ee1eee1eee1e11e1ee1eee1eee1e11e1ee1eee1e11e1ee1e11e111e111e1ee1e11e111e111e1ee1e11e111e1dd2d22d2dd2ddd2d22d2dd2d22d222d222d2dd2d22d222d222d2dd2d22d222d2dd2d22d2dd2ddd2d22d2dd2d22d222d222d2dd2d22d222d222d2dd2d22d222d2dd2d22d2dd2ddd2d22d2dd2d22d222d222d2dd2d22d222d222d2dd2d22d222d222d2dd2d22d222d2dd2d22d2dd2ddd2ddd2d22d2dd2ddd2ddd2d22d2dd2ddd2dbb4b44b4bb4bbb4b44b4bb4b44b444b444b4bb4b44b444b444b4bb4b44b444b4bb4b44b4bb4bbb4b44b4bb4b44b444b444b4bb4b44b444b444b4bb4b44b444b4bb4b44b4bb4bbb4b44b4bb4b44b444b444b4bb4b44b444b444b4bb4b44b444b444b4bb4b44b444b4bb4b44b4bb4bbb4bbb4b44b4bb4bbb4bbb4b44b4bb4bbb4b77878878778777878878778788788878887877878878887888787787887888787787887877877787887877878878887888787787887888788878778788788878778788787787778788787787887888788878778788788878887877878878887888787787887888787787887877877787778788787787778777878878778777871e11e1ee1e111e11e1ee1e11e1eee1eee1ee1e11e1eee1eee1ee1e11e1eee1ee1e11e1ee1e111e11e1ee1e11e1eee1eee1ee1e11e1eee1eee1ee1e11e1eee1ee1e11e1ee1e111e11e1ee1e11e1eee1eee1ee1e11e1eee1eee1ee1e11e1eee1eee1ee1e11e1eee1ee1e11e1ee1e111e111e11e1ee1e111e111e11e1ee1e111e11d2dd2d22d2ddd2dd2d22d2dd2d222d222d22d2dd2d222d222d22d2dd2d222d22d2dd2d22d2ddd2dd2d22d2dd2d222d222d22d2dd2d222d222d22d2dd2d222d22d2dd2d22d2ddd2dd2d22d2dd2d222d222d22d2dd2d222d222d22d2dd2d222d222d22d2dd2d222d22d2dd2d22d2ddd2ddd2dd2d22d2ddd2ddd2dd2d22d2ddd2ddb4bb4b44b4bbb4bb4b44b4bb4b444b444b44b4bb4b444b444b44b4bb4b444b44b4bb4b44b4bbb4bb4b44b4bb4b444b444b44b4bb4b444b444b44b4bb4b444b44b4bb4b44b4bbb4bb4b44b4bb4b444b444b44b4bb4b444b444b44b4bb4b444b444b44b4bb4b444b44b4bb4b44b4bbb4bbb4bb4b44b4bbb4bbb4bb4b44b4bbb4bb7877878878777877878878778788878887887877878887888788787787888788787787887877787787887877878887888788787787888788878878778788878878778788787778778788787787888788878878778788878887887877878887888788787787888788787787887877787778778788787778777877878878777877e1111eeee111e1111eeee1111eee1eee1eeee1111eee1eee1eeee1111eee1eeee1111eeee111e1111eeee1111eee1eee1eeee1111eee1eee1eeee1111eee1eeee1111eeee111e1111eeee1111eee1eee1eeee1111eee1eee1eeee1111eee1eee1eeee1111eee1eeee1111eeee111e111e1111eeee111e111e1111eeee111e1112dddd2222ddd2dddd2222dddd222d222d2222dddd222d222d2222dddd222d2222dddd2222ddd2dddd2222dddd222d222d2222dddd222d222d2222dddd222d2222dddd2222ddd2dddd2222dddd222d222d2222dddd222d222d2222dddd222d222d2222dddd222d2222dddd2222ddd2ddd2dddd2222ddd2ddd2dddd2222ddd2ddd4bbbb4444bbb4bbbb4444bbbb444b444b4444bbbb444b444b4444bbbb444b4444bbbb4444bbb4bbbb4444bbbb444b444b4444bbbb444b444b4444bbbb444b4444bbbb4444bbb4bbbb4444bbbb444b444b4444bbbb444b444b4444bbbb444b444b4444bbbb444b4444bbbb4444bbb4bbb4bbbb4444bbb4bbb4bbbb4444bbb4bbb8777788887778777788887777888788878888777788878887888877778887888877778888777877778888777788878887888877778887888788887777888788887777888877787777888877778887888788887777888788878888777788878887888877778887888877778888777877787777888877787778777788887778777111eeee1eee1eee1eee1111e111e111eeee1111e111e111eeee1111e111e111e111eeee1eee1eee1eee1111e111e111eeee1111e111e111eeee1111e111e111e111eeee1eee1eee1eee1111e111e111eeee1111e111e111eeee1111e111e111eeee1111e111e111e111eeee1eee1eee1111eeee1eee1eee1111eeee1eee1eee1ddd2222d222d222d222dddd2ddd2ddd2222dddd2ddd2ddd2222dddd2ddd2ddd2ddd2222d222d222d222dddd2ddd2ddd2222dddd2ddd2ddd2222dddd2ddd2ddd2ddd2222d222d222d222dddd2ddd2ddd2222dddd2ddd2ddd2222dddd2ddd2ddd2222dddd2ddd2ddd2ddd2222d222d222dddd2222d222d222dddd2222d222d222dbbb4444b444b444b444bbbb4bbb4bbb4444bbbb4bbb4bbb4444bbbb4bbb4bbb4bbb4444b444b444b444bbbb4bbb4bbb4444bbbb4bbb4bbb4444bbbb4bbb4bbb4bbb4444b444b444b444bbbb4bbb4bbb4444bbbb4bbb4bbb4444bbbb4bbb4bbb4444bbbb4bbb4bbb4bbb4444b444b444bbbb4444b444b444bbbb4444b444b444b7778888788878887888777787778777888877778777877788887777877787778777888878887888788877778777877788887777877787778888777787778777877788887888788878887777877787778888777787778777888877778777877788887777877787778777888878887888777788887888788877778888788878887ee1e11e111e111e111e1ee1eee1eee1e11e1ee1eee1eee1e11e1ee1eee1eee1eee1e11e111e111e111e1ee1eee1eee1e11e1ee1eee1eee1e11e1ee1eee1eee1eee1e11e111e111e111e1ee1eee1eee1e11e1ee1eee1eee1e11e1ee1eee1eee1e11e1ee1eee1eee1eee1e11e111e111e1ee1e11e111e111e1ee1e11e111e111e122d2dd2ddd2ddd2ddd2d22d222d222d2dd2d22d222d222d2dd2d22d222d222d222d2dd2ddd2ddd2ddd2d22d222d222d2dd2d22d222d222d2dd2d22d222d222d222d2dd2ddd2ddd2ddd2d22d222d222d2dd2d22d222d222d2dd2d22d222d222d2dd2d22d222d222d222d2dd2ddd2ddd2d22d2dd2ddd2ddd2d22d2dd2ddd2ddd2d44b4bb4bbb4bbb4bbb4b44b444b444b4bb4b44b444b444b4bb4b44b444b444b444b4bb4bbb4bbb4bbb4b44b444b444b4bb4b44b444b444b4bb4b44b444b444b444b4bb4bbb4bbb4bbb4b44b444b444b4bb4b44b444b444b4bb4b44b444b444b4bb4b44b444b444b444b4bb4bbb4bbb4b44b4bb4bbb4bbb4b44b4bb4bbb4bbb4b8878778777877787778788788878887877878878887888787787887888788878887877877787778777878878887888787787887888788878778788788878887888787787778777877787887888788878778788788878887877878878887888787787887888788878887877877787778788787787778777878878778777877787e1ee1e111e111e111e11e1eee1eee1ee1e11e1eee1eee1ee1e11e1eee1eee1eee1ee1e111e111e111e11e1eee1eee1ee1e11e1eee1eee1ee1e11e1eee1eee1eee1ee1e111e111e111e11e1eee1eee1ee1e11e1eee1eee1ee1e11e1eee1eee1ee1e11e1eee1eee1eee1ee1e111e111e11e1ee1e111e111e11e1ee1e111e111e112d22d2ddd2ddd2ddd2dd2d222d222d22d2dd2d222d222d22d2dd2d222d222d222d22d2ddd2ddd2ddd2dd2d222d222d22d2dd2d222d222d22d2dd2d222d222d222d22d2ddd2ddd2ddd2dd2d222d222d22d2dd2d222d222d22d2dd2d222d222d22d2dd2d222d222d222d22d2ddd2ddd2dd2d22d2ddd2ddd2dd2d22d2ddd2ddd2dd4b44b4bbb4bbb4bbb4bb4b444b444b44b4bb4b444b444b44b4bb4b444b444b444b44b4bbb4bbb4bbb4bb4b444b444b44b4bb4b444b444b44b4bb4b444b444b444b44b4bbb4bbb4bbb4bb4b444b444b44b4bb4b444b444b44b4bb4b444b444b44b4bb4b444b444b444b44b4bbb4bbb4bb4b44b4bbb4bbb4bb4b44b4bbb4bbb4bb87887877787778777877878887888788787787888788878878778788878887888788787778777877787787888788878878778788878887887877878887888788878878777877787778778788878887887877878887888788787787888788878878778788878887888788787778777877878878777877787787887877787778771eeee111e111e111e1111eee1eee1eeee1111eee1eee1eeee1111eee1eee1eee1eeee111e111e111e1111eee1eee1eeee1111eee1eee1eeee1111eee1eee1eee1eeee111e111e111e1111eee1eee1eeee1111eee1eee1eeee1111eee1eee1eeee1111eee1eee1eee1eeee111e111e1111eeee111e111e1111eeee111e111e111d2222ddd2ddd2ddd2dddd222d222d2222dddd222d222d2222dddd222d222d222d2222ddd2ddd2ddd2dddd222d222d2222dddd222d222d2222dddd222d222d222d2222ddd2ddd2ddd2dddd222d222d2222dddd222d222d2222dddd222d222d2222dddd222d222d222d2222ddd2ddd2dddd2222ddd2ddd2dddd2222ddd2ddd2dddb4444bbb4bbb4bbb4bbbb444b444b4444bbbb444b444b4444bbbb444b444b444b4444bbb4bbb4bbb4bbbb444b444b4444bbbb444b444b4444bbbb444b444b444b4444bbb4bbb4bbb4bbbb444b444b4444bbbb444b444b4444bbbb444b444b4444bbbb444b444b444b4444bbb4bbb4bbbb4444bbb4bbb4bbbb4444bbb4bbb4bbb7888877787778777877778887888788887777888788878888777788878887888788887778777877787777888788878888777788878887888877778887888788878888777877787778777788878887888877778887888788887777888788878888777788878887888788887778777877778888777877787777888877787778777
def blueHiPacked : Nat := 0xffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff00000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff00000000000000000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff0000ffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff00000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff0000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def c5Packed : Nat := 0x0443090e6214c7280620a16a435cf6b1ee6254b4254b4b1ee635cf6a16a48062014c7290e6204430c272856d7ad2f6a46538675bcf3fee77dfee37ace37ac77dfef3fee675bc46538d2f6a56d7ac272846538d2f6a56d7ac2728e37ac77dfef3fee675bc675bcf3fee77dfee37acc272856d7ad2f6a465388062014c7290e6204430254b4b1ee635cf6a16a4a16a435cf6b1ee6254b40443090e6214c7280620
def w0Packed : Nat := 0x00000000000000000000024004200000000004200240000000000000000000000000000000000000000008100180000000000180081000000000000000000000000000000000000000004002200400000000200440020000000000000000000000000000000000000000100880010000000080011008000000000000000000000000000000000000042000000000024002400000000004200000000000000000000000000000000001800000000008100810000000000180000000000000000000000000000000002004000000004002400200000000200400000000000000000000000000000000800100000000100810080000000080010000000000000000000004200240000000000000000000000000000000000000000002400420000000000180081000000000000000000000000000000000000000000810018000000000200440020000000000000000000000000000000000000000400220040000000080011008000000000000000000000000000000000000000010088001000002400000000004200000000000000000000000000000000004200000000002400810000000000180000000000000000000000000000000000180000000000810400200000000200400000000000000000000000000000000200400000000400210080000000080010000000000000000000000000000000080010000000010080000000000000000000004200240000000000240042000000000000000000000000000000000000000000180081000000000081001800000000000000000000000000000000000000000200440020000000040022004000000000000000000000000000000000000000080011008000000001008800100000000000000000000000000000000000002400000000004200420000000000240000000000000000000000000000000000810000000000180018000000000081000000000000000000000000000000000400200000000200420040000000040020000000000000000000000000000000010080000000080018001000000001008000000000000000000000240042000000000000000000000000000000000000000000420024000000000081001800000000000000000000000000000000000000000018008100000000040022004000000000000000000000000000000000000000020044002000000001008800100000000000000000000000000000000000000008001100800000420000000000240000000000000000000000000000000000240000000000420018000000000081000000000000000000000000000000000081000000000018020040000000040020000000000000000000000000000000040020000000020048001000000001008000000000000000000000000000000001008000000008001
def fcPacked : Nat := 0x9009000000009009000000000000000000000000000000009009000000009009600600000000600600000000000000000000000000000000600600000000600609900000000009900000000000000000000000000000000009900000000009900660000000000660000000000000000000000000000000000660000000000660000090099009000000000000000000000000000000000000000090099009000000006006600600000000000000000000000000000000000000006006600600000000099009900000000000000000000000000000000000000000099009900000000006600660000000000000000000000000000000000000000006600660000000000000000000009009000000009009900900000000900900000000000000000000000000000000600600000000600660060000000060060000000000000000000000000000000009900000000009900990000000000990000000000000000000000000000000000660000000000660066000000000066000000000000000000000000000000000000090099009000000009009900900000000000000000000000000000000000000006006600600000000600660060000000000000000000000000000000000000000099009900000000009900990000000000000000000000000000000000000000006600660000000000660066000000000000000000000
def pabcPacked : Nat := 0xdcefdceffecdfecddcefdceffecdfecdfecdfecddcefdceffecdfecddcefdcefdcefdceffecdfecddcefdceffecdfecdfecdfecddcefdceffecdfecddcefdceffecdfecddcefdceffecdfecddcefdcefdcefdceffecdfecddcefdceffecdfecdfecdfecddcefdceffecdfecddcefdcefdcefdceffecdfecddcefdceffecdfecd89ba89baab98ab9889ba89baab98ab98ab98ab9889ba89baab98ab9889ba89ba89ba89baab98ab9889ba89baab98ab98ab98ab9889ba89baab98ab9889ba89baab98ab9889ba89baab98ab9889ba89ba89ba89baab98ab9889ba89baab98ab98ab98ab9889ba89baab98ab9889ba89ba89ba89baab98ab9889ba89baab98ab9854675467764576455467546776457645764576455467546776457645546754675467546776457645546754677645764576457645546754677645764554675467764576455467546776457645546754675467546776457645546754677645764576457645546754677645764554675467546754677645764554675467764576450132013223102310013201322310231023102310013201322310231001320132013201322310231001320132231023102310231001320132231023100132013223102310013201322310231001320132013201322310231001320132231023102310231001320132231023100132013201320132231023100132013223102310
def orientBetaPacked : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33ccffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000033cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000033cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def blueMaskN (x : Nat) : Nat :=
  bindNat ((blueLoPacked >>> ((x &&& 31) <<< 10)) &&& mask1024) fun mlo =>
  bindNat ((blueHiPacked >>> ((x >>> 5) <<< 10)) &&& mask1024) fun mhi =>
  match (maskQ0 >>> x) &&& 1 with
  | 0 => mlo ^^^ mhi ^^^ mask1024
  | _ => mlo ^^^ mhi

def blueMask (x : Fin 1024) : Nat := blueMaskN x.val

def redAllMaskN (x : Nat) : Nat := mask1024 ^^^ blueMaskN x
def redAllMask (x : Fin 1024) : Nat := redAllMaskN x.val

def fMaskN (x : Nat) : Nat :=
  bindNat ((c5Packed >>> (5 * (x &&& 255))) &&& 31) fun k5 =>
  bindNat ((w0Packed >>> (k5 <<< 8)) &&& mask256) fun wm =>
  bindNat ((fcPacked >>> ((k5 &&& 15) <<< 8)) &&& mask256) fun fcm =>
  bindNat (x >>> 8) fun hi =>
  (wm <<< ((hi ^^^ 1) <<< 8)) ||| (wm <<< ((hi ^^^ 3) <<< 8)) ||| (fcm <<< ((hi ^^^ 2) <<< 8))

def fMask (x : Fin 1024) : Nat := fMaskN x.val

def wMaskN (x : Nat) : Nat :=
  bindNat ((c5Packed >>> (5 * (x &&& 255))) &&& 31) fun k5 =>
  bindNat ((w0Packed >>> (k5 <<< 8)) &&& mask256) fun wm =>
  (wm <<< ((x >>> 8) <<< 8)) ^^^ (1 <<< x)

def wMask (x : Fin 1024) : Nat := wMaskN x.val

def orientBetaMaskN (x : Nat) : Nat :=
  bindNat ((pabcPacked >>> (x <<< 2)) &&& 15) fun kp =>
  (orientBetaPacked >>> (kp <<< 10)) &&& mask1024

def orientBetaMask (x : Fin 1024) : Nat := orientBetaMaskN x.val

@[inline] def pack2048Bit (hiBit sameLayer diffLayer : Nat) : Nat :=
  match hiBit with
  | 0 => sameLayer ||| (diffLayer <<< 1024)
  | _ => diffLayer ||| (sameLayer <<< 1024)

def rm1N (u : Nat) : Nat :=
  bindNat (u >>> 10) fun a =>
  bindNat (u &&& 1023) fun x =>
  bindNat (blueMaskN x) fun q0 =>
  bindNat (wMaskN x) fun w =>
  pack2048Bit a q0 (q0 ^^^ w)

def rm2N (u : Nat) : Nat :=
  bindNat (u >>> 10) fun a =>
  bindNat (u &&& 1023) fun x =>
  bindNat (fMaskN x) fun f =>
  bindNat (f &&& orientBetaMaskN x) fun fb =>
  pack2048Bit a (f ^^^ fb) fb

def rm3N (u : Nat) : Nat :=
  bindNat (u >>> 10) fun a =>
  bindNat (u &&& 1023) fun x =>
  pack2048Bit a 0 (wMaskN x)

def rm13N (u : Nat) : Nat :=
  bindNat (blueMaskN (u &&& 1023)) fun q0 =>
  q0 ||| (q0 <<< 1024)

def rmAN (u : Nat) : Nat :=
  bindNat (u >>> 10) fun a =>
  bindNat (u &&& 1023) fun x =>
  bindNat (blueMaskN x) fun q0 =>
  bindNat (fMaskN x) fun f =>
  bindNat (f &&& orientBetaMaskN x) fun fb =>
  pack2048Bit a (q0 ||| (f ^^^ fb)) (q0 ||| fb)

def bm1N (u : Nat) : Nat :=
  bindNat (u >>> 10) fun a =>
  bindNat (u &&& 1023) fun x =>
  bindNat (redAllMaskN x) fun q1 =>
  bindNat (fMaskN x) fun f =>
  bindNat (f &&& orientBetaMaskN x) fun fb =>
  bindNat (q1 ^^^ f) fun q1NoF =>
  pack2048Bit a (q1NoF ||| fb) (q1NoF ||| (f ^^^ fb))

def bm2N (u : Nat) : Nat := rm2N u
def bm3N (u : Nat) : Nat := rm3N u

def bm13N (u : Nat) : Nat :=
  bindNat (u >>> 10) fun a =>
  bindNat (u &&& 1023) fun x =>
  bindNat (redAllMaskN x) fun q1 =>
  bindNat (fMaskN x) fun f =>
  bindNat (f &&& orientBetaMaskN x) fun fb =>
  bindNat (q1 ^^^ f) fun q1NoF =>
  pack2048Bit a (q1NoF ||| fb) (q1NoF ||| (f ^^^ fb) ||| wMaskN x)

def bmAN (u : Nat) : Nat :=
  bindNat (u >>> 10) fun a =>
  bindNat (u &&& 1023) fun x =>
  bindNat (redAllMaskN x) fun q1 =>
  pack2048Bit a q1 (q1 ||| wMaskN x)

def rm1 (u : Fin 2048) : Nat := rm1N u.val
def rm2 (u : Fin 2048) : Nat := rm2N u.val
def rm3 (u : Fin 2048) : Nat := rm3N u.val
def rm13 (u : Fin 2048) : Nat := rm13N u.val
def rmA (u : Fin 2048) : Nat := rmAN u.val
def bm1 (u : Fin 2048) : Nat := bm1N u.val
def bm2 (u : Fin 2048) : Nat := bm2N u.val
def bm3 (u : Fin 2048) : Nat := bm3N u.val
def bm13 (u : Fin 2048) : Nat := bm13N u.val
def bmA (u : Fin 2048) : Nat := bmAN u.val

/-! ### Part 4: Primitive Automorphisms (`Fin 2048` and Raw-`Nat` Fast Evaluators) -/

def refl10N (w x : Nat) : Nat := if B10N x w then x ^^^ w else x

def refl10 (w x : Fin 1024) : Fin 1024 :=
  if B10 x w then xor10 x w else x

def swapTwoN (i j x : Nat) : Nat :=
  if ((x >>> i) &&& 1) == ((x >>> j) &&& 1) then x else x ^^^ ((1 <<< i) ||| (1 <<< j))

def swapTwoBits (i j : Fin 10) (x : Fin 1024) : Fin 1024 :=
  if bit10 x i.val == bit10 x j.val then x
  else ⟨x.val ^^^ ((1 <<< i.val) ||| (1 <<< j.val)), by
    have hi : 1 <<< i.val < 2 ^ 10 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) i.isLt
    have hj : 1 <<< j.val < 2 ^ 10 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) j.isLt
    exact Nat.xor_lt_two_pow x.isLt (Nat.or_lt_two_pow hi hj)⟩

def swapPair (p : Fin 3) (x : Fin 1024) : Fin 1024 :=
  swapTwoBits ⟨2 * p.val, by omega⟩ ⟨2 * p.val + 2, by omega⟩
    (swapTwoBits ⟨2 * p.val + 1, by omega⟩ ⟨2 * p.val + 3, by omega⟩ x)

def flipPair (p : Fin 4) (x : Fin 1024) : Fin 1024 :=
  swapTwoBits ⟨2 * p.val, by omega⟩ ⟨2 * p.val + 1, by omega⟩ x

def liftLinear (L : Fin 1024 → Fin 1024) (maskH : Nat) (u : Fin 2048) : Fin 2048 :=
  mk2048 (xor (layer2048 u) (maskH.testBit (base2048 u).val)) (L (base2048 u))

def flipBit (u : Fin 2048) : Fin 2048 := mk2048 (!layer2048 u) (base2048 u)

def swapW (w : Fin 1024) (u : Fin 2048) : Fin 2048 :=
  mk2048 (!layer2048 u) (xor10 (base2048 u) w)

def transL (t : Fin 1024) (u : Fin 2048) : Fin 2048 :=
  let x := base2048 u
  let h := if !part10 x then betaK3 x t else xor (betaK3 t x) (betaK3 t t)
  mk2048 (xor (layer2048 u) h) (xor10 x t)

def hLRN (x : Nat) : Bool :=
  bindNat (refl10N 853 x) fun gx =>
  if !part10N x then betaK3N 256 gx else xor (betaK3N gx 256) (betaK3N 256 256)

def hLR (x : Fin 1024) : Bool := hLRN x.val

def permLR (u : Fin 2048) : Fin 2048 :=
  let x := base2048 u
  mk2048 (xor (layer2048 u) (hLR x)) (xor10 (refl10 853 x) 256)

def permLRInv (v : Fin 2048) : Fin 2048 :=
  let x := refl10 853 (xor10 (base2048 v) 256)
  mk2048 (xor (layer2048 v) (hLR x)) x

def maskH_swap0 : Nat := 0x2184218448124812481248122184218421842184481248124812481221842184699669966996699600000000000000000000000000000000699669966996699621842184481248124812481221842184218421844812481248124812218421840000000000000000699669966996699669966996699669960000000000000000
def maskH_flip0 : Nat := 0x77ee77eeee77ee7777ee77eeee77ee77ee77ee7777ee77eeee77ee7777ee77ee118811888811881111881188881188118811881111881188881188111188118877ee77eeee77ee7777ee77eeee77ee77ee77ee7777ee77eeee77ee7777ee77ee1188118888118811118811888811881188118811118811888811881111881188
def maskH_flip1 : Nat := 0x366c366cc663c663366c366cc663c663c663c663366c366cc663c663366c366c300c300cc003c003300c300cc003c003c003c003300c300cc003c003300c300c366c366cc663c663366c366cc663c663c663c663366c366cc663c663366c366c300c300cc003c003300c300cc003c003c003c003300c300cc003c003300c300c
def maskH_flip2 : Nat := 0x33cc66666666cc3333cc66666666cc33cc336666666633cccc336666666633cc33cc00000000cc3333cc00000000cc33cc330000000033cccc330000000033cc33cc66666666cc3333cc66666666cc33cc336666666633cccc336666666633cc33cc00000000cc3333cc00000000cc33cc330000000033cccc330000000033cc
def maskH_flip3 : Nat := 0x33cc33cccc33cc3366666666666666666666666666666666cc33cc3333cc33cc33cc33cccc33cc3300000000000000000000000000000000cc33cc3333cc33cc33cc33cccc33cc3366666666666666666666666666666666cc33cc3333cc33cc33cc33cccc33cc3300000000000000000000000000000000cc33cc3333cc33cc
def maskH_refl63  : Nat := 0x724e27e44e72e427724e27e44e72e427e4274e7227e4724ee4274e7227e4724e1248218448128421124821844812842184214812218412488421481221841248724e27e44e72e427724e27e44e72e427e4274e7227e4724ee4274e7227e4724e1248218448128421124821844812842184214812218412488421481221841248
def maskH_refl341 : Nat := 0x33cc33cccc33cc33cc33cc3333cc33cc33cc33cccc33cc33cc33cc3333cc33ccffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff000000000000000033cc33cccc33cc33cc33cc3333cc33cc33cc33cccc33cc33cc33cc3333cc33cc
def maskH_refl512 : Nat := 0xffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000
def maskH_refl527 : Nat := 0x9900990099009909ff99ff99ff99ff99ff99ff99ff99ff9099009900990099096699669966996690000000000000000000000000000000096699669966996696006600660066006f66ff66ff66ff66ff66ff66ff66ff66f60066006600660060000000000000000966996699669966996699669966996690000000000000000
def maskH_refl767 : Nat := 0x990900990090990f99f9ff99ff9f99ff99f9ff99ff9f99f0990900990090990966969966996966900000000000000000000000000000000966969966996966960060660066060066ff6f66ff66f6ff66ff6f66ff66f6ff660060660066060060000000000000000699696699669699669969669966969960000000000000000
def maskH_refl854 : Nat := 0x2244224444224422224422444422442244224422224422444422442222442244118811888811881111881188881188118811881111881188881188111188118811881188881188111188118888118811881188111188118888118811118811882244224444224422224422444422442244224422224422444422442222442244

def baseAut2048 (idx : Nat) : Fin 2048 → Fin 2048 :=
  match idx with
  | 0  => liftLinear (swapPair 0) maskH_swap0
  | 1  => liftLinear (swapPair 1) 0
  | 2  => liftLinear (swapPair 2) 0
  | 3  => liftLinear (flipPair 0) maskH_flip0
  | 4  => liftLinear (flipPair 1) maskH_flip1
  | 5  => liftLinear (flipPair 2) maskH_flip2
  | 6  => liftLinear (flipPair 3) maskH_flip3
  | 7  => liftLinear (refl10 3)   maskH_flip0
  | 8  => liftLinear (refl10 63)  maskH_refl63
  | 9  => liftLinear (refl10 341) maskH_refl341
  | 10 => liftLinear (refl10 512) maskH_refl512
  | 11 => liftLinear (refl10 527) maskH_refl527
  | 12 => liftLinear (refl10 767) maskH_refl767
  | 13 => liftLinear (refl10 854) maskH_refl854
  | 14 => permLR
  | 15 => permLRInv
  | 16 => swapW 15
  | 17 => swapW 255
  | _  => id

def isWReflN (w : Nat) : Bool :=
  Q10N w && inWN (refl10N w 15) && inWN (refl10N w 51) && inWN (refl10N w 195)

def isWRefl (w : Fin 1024) : Bool := isWReflN w.val
def wRefl (w : Fin 1024) (u : Fin 2048) : Fin 2048 :=
  mk2048 (layer2048 u) (refl10 w (base2048 u))
def flipCoset (c : Fin 128) (u : Fin 2048) : Fin 2048 :=
  if cidOf (base2048 u) == c then flipBit u else u

@[inline] def liftLinN (g : Nat → Nat) (mH : Nat) (u : Nat) : Nat :=
  bindNat (u &&& 1023) fun x =>
  bindNat (g x) fun gx =>
  let a := u >>> 10
  let a' := a ^^^ ((mH >>> x) &&& 1)
  (a' <<< 10) ||| gx

def applyBasePrimN (idx u : Nat) : Nat :=
  match idx with
  | 0  => liftLinN (fun x => swapTwoN 0 2 (swapTwoN 1 3 x)) maskH_swap0 u
  | 1  => (u &&& 1024) ||| swapTwoN 2 4 (swapTwoN 3 5 (u &&& 1023))
  | 2  => (u &&& 1024) ||| swapTwoN 4 6 (swapTwoN 5 7 (u &&& 1023))
  | 3  => liftLinN (swapTwoN 0 1) maskH_flip0 u
  | 4  => liftLinN (swapTwoN 2 3) maskH_flip1 u
  | 5  => liftLinN (swapTwoN 4 5) maskH_flip2 u
  | 6  => liftLinN (swapTwoN 6 7) maskH_flip3 u
  | 7  => liftLinN (refl10N 3)   maskH_flip0 u
  | 8  => liftLinN (refl10N 63)  maskH_refl63 u
  | 9  => liftLinN (refl10N 341) maskH_refl341 u
  | 10 => liftLinN (refl10N 512) maskH_refl512 u
  | 11 => liftLinN (refl10N 527) maskH_refl527 u
  | 12 => liftLinN (refl10N 767) maskH_refl767 u
  | 13 => liftLinN (refl10N 854) maskH_refl854 u
  | 14 =>
    bindNat (u &&& 1023) fun x =>
    bindNat (refl10N 853 x) fun gx =>
    let a := u >>> 10
    let a' := if hLRN x then a ^^^ 1 else a
    (a' <<< 10) ||| (gx ^^^ 256)
  | 15 =>
    bindNat (refl10N 853 ((u &&& 1023) ^^^ 256)) fun x =>
    let a := u >>> 10
    let a' := if hLRN x then a ^^^ 1 else a
    (a' <<< 10) ||| x
  | 16 => u ^^^ 1039
  | 17 => u ^^^ 1279
  | _  => u

def applyRedWPrimN (idx u : Nat) : Nat :=
  match idx with
  | 0 => (u &&& 1024) ||| swapTwoN 0 2 (swapTwoN 1 3 (u &&& 1023))
  | 1 => (u &&& 1024) ||| swapTwoN 2 4 (swapTwoN 3 5 (u &&& 1023))
  | 2 => (u &&& 1024) ||| swapTwoN 4 6 (swapTwoN 5 7 (u &&& 1023))
  | 3 => (u &&& 1024) ||| swapTwoN 0 1 (u &&& 1023)
  | 4 => (u &&& 1024) ||| swapTwoN 2 3 (u &&& 1023)
  | 5 => (u &&& 1024) ||| swapTwoN 4 5 (u &&& 1023)
  | 6 => (u &&& 1024) ||| swapTwoN 6 7 (u &&& 1023)
  | 7 => u ^^^ 1039
  | k + 8 =>
    if k < 1024 && isWReflN k then (u &&& 1024) ||| refl10N k (u &&& 1023) else u

def applyWordN (prim : Nat → Nat → Nat) (w : List Nat) (u : Nat) : Nat :=
  w.foldr (fun idx acc => bindNat acc fun a => prim idx a) u

/-! ### Part 5: Raw-`Nat` Orbit-Tree Verifiers & Branchless Kronecker Leaf Evaluators -/

def walkOrbitN (prim : Nat → Nat → Nat) (words : List (List Nat)) (canFlip : Nat → Bool)
    (nbMask : Nat) (r : Nat) (edges : List (Nat × Option Nat)) : Option (Nat × Nat) :=
  if !(r < 2048 && ((nbMask >>> r) &&& 1) == 1) then none
  else
    let rec go (es : List (Nat × Option Nat)) (reached : Nat) (cnt : Nat) : Option (Nat × Nat) :=
      match es with
      | [] => some (reached, cnt)
      | (par, oidx) :: rest =>
        bindNat reached fun rch =>
        bindNat cnt fun c =>
        if ((rch >>> par) &&& 1) == 0 then none
        else
          match oidx with
          | none =>
            if !canFlip par then none
            else
              bindNat (par ^^^ 1024) fun ch =>
              if ((nbMask >>> ch) &&& 1) == 0 || ((rch >>> ch) &&& 1) == 1 then none
              else go rest (rch ||| (1 <<< ch)) (c + 1)
          | some gi =>
            match words[gi]? with
            | none => none
            | some w =>
              bindNat (applyWordN prim w par) fun ch =>
              if ((nbMask >>> ch) &&& 1) == 0 || ((rch >>> ch) &&& 1) == 1 then none
              else go rest (rch ||| (1 <<< ch)) (c + 1)
    go edges (1 <<< r) 1

def checkOrbitTreesN (prim : Nat → Nat → Nat) (words : List (List Nat)) (canFlip : Nat → Bool)
    (nbMask : Nat) (orbits : List (Nat × Nat × List (Nat × Option Nat))) : Bool :=
  let rec go (os : List (Nat × Nat × List (Nat × Option Nat))) (allReached : Nat) : Bool :=
    match os with
    | [] => allReached == nbMask
    | (r, m, edges) :: rest =>
      bindNat allReached fun ar =>
      match walkOrbitN prim words canFlip nbMask r edges with
      | none => false
      | some (reached, cnt) =>
        bindNat reached fun rch =>
        if cnt != m || (ar &&& rch) != 0 then false
        else go rest (ar ||| rch)
  go orbits 0

def checkStabN (prim : Nat → Nat → Nat) (v0 v1 : Nat) (fixed : List Nat) (words : List (List Nat)) : Bool :=
  words.all (fun w =>
    bindNat (applyWordN prim w v0) fun gv0 =>
    bindNat (applyWordN prim w v1) fun gv1 =>
    ((gv0 == v0 && gv1 == v1) || (gv0 == v1 && gv1 == v0)) &&
    fixed.all (fun v => applyWordN prim w v == v))

def monomNat (a b : Nat) : Nat := 1 <<< (56 * (22 * a + b))

def insertBucket (q r : Nat) (bit : Nat) : List ((Nat × Nat) × Nat) → List ((Nat × Nat) × Nat)
  | [] => [((q, r), bit)]
  | (k, m) :: rest =>
    if k.1 == q && k.2 == r then (k, m ||| bit) :: rest
    else (k, m) :: insertBucket q r bit rest

def evalLeafBucketStep (u1 u2 u3 : Nat) (hasM2 : Bool) (qu ru : Nat) (acc : Nat)
    (p : (Nat × Nat) × Nat) : Nat :=
  let ((qv, rv), bmask) := p
  bindNat acc fun a0 =>
  bindNat (pop2048 (bmask &&& u1)) fun c1 =>
  bindNat (if c1 == 0 then a0 else a0 + (c1 <<< (56 * (22 * (qu + qv) + (ru + rv))))) fun acc1 =>
  bindNat (if hasM2 then
      bindNat (pop2048 (bmask &&& u2)) fun c2 =>
      if c2 == 0 then acc1 else acc1 + (c2 <<< (56 * (22 * (qu + qv + 1) + (ru + rv))))
    else acc1) fun acc2 =>
  bindNat (pop2048 (bmask &&& u3)) fun c3 =>
  if c3 == 0 then acc2 else acc2 + (c3 <<< (56 * (22 * (qu + qv) + (ru + rv + 1))))

/-- Fused vertex masks `(u1, u2, u3)` computing `c5`/`w0`/`fMask`/`orientBetaMask` ONCE per vertex.
    Modes: `0 = RedW` (no M2), `1 = BlueW` (no M2), `2 = RedF` (with M2), `3 = BlueF` (with M2). -/
def evalLeafVertexMode (mode : Nat) (buckets : List ((Nat × Nat) × Nat)) (u qu ru : Nat) : Nat :=
  bindNat (u >>> 10) fun a =>
  bindNat (u &&& 1023) fun x =>
  bindNat ((c5Packed >>> (5 * (x &&& 255))) &&& 31) fun k5 =>
  bindNat ((w0Packed >>> (k5 <<< 8)) &&& mask256) fun wm =>
  bindNat (x >>> 8) fun hi =>
  bindNat ((wm <<< (hi <<< 8)) ^^^ (1 <<< x)) fun w =>
  bindNat (pack2048Bit a 0 w) fun u3 =>
  match mode with
  | 0 => -- RedW (m1 = rm1N, hasM2 = false, m3 = rm3N)
    bindNat (blueMaskN x) fun q0 =>
    bindNat (pack2048Bit a q0 (q0 ^^^ w)) fun u1 =>
    buckets.foldl (evalLeafBucketStep u1 0 u3 false qu ru) 0
  | 1 => -- BlueW (m1 = bm1N, hasM2 = false, m3 = bm3N)
    bindNat (redAllMaskN x) fun q1 =>
    bindNat ((fcPacked >>> ((k5 &&& 15) <<< 8)) &&& mask256) fun fcm =>
    bindNat ((wm <<< ((hi ^^^ 1) <<< 8)) ||| (wm <<< ((hi ^^^ 3) <<< 8)) ||| (fcm <<< ((hi ^^^ 2) <<< 8))) fun f =>
    bindNat (f &&& orientBetaMaskN x) fun fb =>
    bindNat (q1 ^^^ f) fun q1NoF =>
    bindNat (pack2048Bit a (q1NoF ||| fb) (q1NoF ||| (f ^^^ fb))) fun u1 =>
    buckets.foldl (evalLeafBucketStep u1 0 u3 false qu ru) 0
  | 2 => -- RedF (m1 = rm1N, m2 = rm2N, m3 = rm3N, hasM2 = true)
    bindNat (blueMaskN x) fun q0 =>
    bindNat ((fcPacked >>> ((k5 &&& 15) <<< 8)) &&& mask256) fun fcm =>
    bindNat ((wm <<< ((hi ^^^ 1) <<< 8)) ||| (wm <<< ((hi ^^^ 3) <<< 8)) ||| (fcm <<< ((hi ^^^ 2) <<< 8))) fun f =>
    bindNat (f &&& orientBetaMaskN x) fun fb =>
    bindNat (pack2048Bit a q0 (q0 ^^^ w)) fun u1 =>
    bindNat (pack2048Bit a (f ^^^ fb) fb) fun u2 =>
    buckets.foldl (evalLeafBucketStep u1 u2 u3 true qu ru) 0
  | _ => -- BlueF (m1 = bm1N, m2 = bm2N, m3 = bm3N, hasM2 = true)
    bindNat (redAllMaskN x) fun q1 =>
    bindNat ((fcPacked >>> ((k5 &&& 15) <<< 8)) &&& mask256) fun fcm =>
    bindNat ((wm <<< ((hi ^^^ 1) <<< 8)) ||| (wm <<< ((hi ^^^ 3) <<< 8)) ||| (fcm <<< ((hi ^^^ 2) <<< 8))) fun f =>
    bindNat (f &&& orientBetaMaskN x) fun fb =>
    bindNat (q1 ^^^ f) fun q1NoF =>
    bindNat (pack2048Bit a (q1NoF ||| fb) (q1NoF ||| (f ^^^ fb))) fun u1 =>
    bindNat (pack2048Bit a (f ^^^ fb) fb) fun u2 =>
    buckets.foldl (evalLeafBucketStep u1 u2 u3 true qu ru) 0

def evalLeafMode (mode : Nat) (useCoset : Bool) (usedC3 : Nat)
    (v0 v1 v2 v3 v4 nbMask : Nat) : Nat :=
  let hasM2 := mode >= 2
  bindNat nbMask fun nb =>
  bindNat (if hasM2 then rm2N v0 else 0) fun m2_0 =>
  bindNat (if hasM2 then rm2N v1 else 0) fun m2_1 =>
  bindNat (if hasM2 then rm2N v2 else 0) fun m2_2 =>
  bindNat (if hasM2 then rm2N v3 else 0) fun m2_3 =>
  bindNat (if hasM2 then rm2N v4 else 0) fun m2_4 =>
  bindNat (rm3N v0) fun m3_0 =>
  bindNat (rm3N v1) fun m3_1 =>
  bindNat (rm3N v2) fun m3_2 =>
  bindNat (rm3N v3) fun m3_3 =>
  bindNat (rm3N v4) fun m3_4 =>
  bindNat (if hasM2 then nb &&& m2_0 else 0) fun q0 =>
  bindNat (if hasM2 then nb &&& m2_1 else 0) fun q1 =>
  bindNat (if hasM2 then nb &&& m2_2 else 0) fun q2 =>
  bindNat (if hasM2 then nb &&& m2_3 else 0) fun q3 =>
  bindNat (if hasM2 then nb &&& m2_4 else 0) fun q4 =>
  bindNat (nb &&& m3_0) fun r0 =>
  bindNat (nb &&& m3_1) fun r1 =>
  bindNat (nb &&& m3_2) fun r2 =>
  bindNat (nb &&& m3_3) fun r3 =>
  bindNat (nb &&& m3_4) fun r4 =>
  let verts := extractMask2048N nb
  let rec build (xs : List Nat) (vs : List (Nat × Nat × Nat)) (bs : List ((Nat × Nat) × Nat)) :
      List (Nat × Nat × Nat) × List ((Nat × Nat) × Nat) :=
    match xs with
    | [] => (vs, bs)
    | u :: rest =>
      let qu := if hasM2 then
        ((q0 >>> u) &&& 1) + ((q1 >>> u) &&& 1) + ((q2 >>> u) &&& 1) + ((q3 >>> u) &&& 1) + ((q4 >>> u) &&& 1)
        else 0
      let ru :=
        ((r0 >>> u) &&& 1) + ((r1 >>> u) &&& 1) + ((r2 >>> u) &&& 1) + ((r3 >>> u) &&& 1) + ((r4 >>> u) &&& 1)
      bindNat qu fun qu0 =>
      bindNat ru fun ru0 =>
      build rest ((u, qu0, ru0) :: vs) (insertBucket qu0 ru0 (1 <<< u) bs)
  match build verts [] [] with
  | (vs, bs) =>
    bindNat (vs.foldl (fun acc (u, qu, ru) =>
      bindNat acc fun a0 =>
      if useCoset then
        bindNat (u &&& 1023) fun xu =>
        if ((usedC3 >>> cidOfN xu) &&& 1) == 0 && ((nb >>> (u ^^^ 1024)) &&& 1) == 1 then
          if u < 1024 then a0 + 2 * evalLeafVertexMode mode bs u qu ru
          else a0
        else a0 + evalLeafVertexMode mode bs u qu ru
      else
        a0 + evalLeafVertexMode mode bs u qu ru) 0) fun inner =>
    let qb := if hasM2 then
      ((m2_0 >>> v1) &&& 1) + ((m2_0 >>> v2) &&& 1) + ((m2_0 >>> v3) &&& 1) + ((m2_0 >>> v4) &&& 1) +
      ((m2_1 >>> v2) &&& 1) + ((m2_1 >>> v3) &&& 1) + ((m2_1 >>> v4) &&& 1) + ((m2_2 >>> v3) &&& 1) +
      ((m2_2 >>> v4) &&& 1) + ((m2_3 >>> v4) &&& 1) else 0
    let rb :=
      ((m3_0 >>> v1) &&& 1) + ((m3_0 >>> v2) &&& 1) + ((m3_0 >>> v3) &&& 1) + ((m3_0 >>> v4) &&& 1) +
      ((m3_1 >>> v2) &&& 1) + ((m3_1 >>> v3) &&& 1) + ((m3_1 >>> v4) &&& 1) + ((m3_2 >>> v3) &&& 1) +
      ((m3_2 >>> v4) &&& 1) + ((m3_3 >>> v4) &&& 1)
    inner <<< (56 * (22 * qb + rb))

/-- Level-4 orbit-reduced leaf evaluator: when `orbits4` is non-empty, verifies `words3`
    stabilizes `(v0, v1, v2, v3, v4)` and partitions `nbMask` into certified L4 orbits,
    evaluating `evalLeafVertexMode` ONLY once per L4 orbit representative! -/
def evalLeafL4Mode (prim : Nat → Nat → Nat) (mode : Nat) (useCoset : Bool) (usedC3 : Nat)
    (v0 v1 v2 v3 v4 nbMask : Nat)
    (words3 : List (List Nat)) (orbits4 : List (Nat × Nat × List (Nat × Option Nat))) : Option Nat :=
  if orbits4.isEmpty then
    some (evalLeafMode mode useCoset usedC3 v0 v1 v2 v3 v4 nbMask)
  else if !checkStabN prim v0 v1 [v2, v3, v4] words3 then none
  else
    bindNat nbMask fun nb =>
    let canFlip : Nat → Bool :=
      if useCoset then fun u => ((usedC3 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false
    if !checkOrbitTreesN prim words3 canFlip nb orbits4 then none
    else
      let hasM2 := mode >= 2
      bindNat (if hasM2 then rm2N v0 else 0) fun m2_0 =>
      bindNat (if hasM2 then rm2N v1 else 0) fun m2_1 =>
      bindNat (if hasM2 then rm2N v2 else 0) fun m2_2 =>
      bindNat (if hasM2 then rm2N v3 else 0) fun m2_3 =>
      bindNat (if hasM2 then rm2N v4 else 0) fun m2_4 =>
      bindNat (rm3N v0) fun m3_0 =>
      bindNat (rm3N v1) fun m3_1 =>
      bindNat (rm3N v2) fun m3_2 =>
      bindNat (rm3N v3) fun m3_3 =>
      bindNat (rm3N v4) fun m3_4 =>
      bindNat (if hasM2 then nb &&& m2_0 else 0) fun q0 =>
      bindNat (if hasM2 then nb &&& m2_1 else 0) fun q1 =>
      bindNat (if hasM2 then nb &&& m2_2 else 0) fun q2 =>
      bindNat (if hasM2 then nb &&& m2_3 else 0) fun q3 =>
      bindNat (if hasM2 then nb &&& m2_4 else 0) fun q4 =>
      bindNat (nb &&& m3_0) fun r0 =>
      bindNat (nb &&& m3_1) fun r1 =>
      bindNat (nb &&& m3_2) fun r2 =>
      bindNat (nb &&& m3_3) fun r3 =>
      bindNat (nb &&& m3_4) fun r4 =>
      let verts := extractMask2048N nb
      let rec buildB (xs : List Nat) (bs : List ((Nat × Nat) × Nat)) : List ((Nat × Nat) × Nat) :=
        match xs with
        | [] => bs
        | u :: rest =>
          let qu := if hasM2 then
            ((q0 >>> u) &&& 1) + ((q1 >>> u) &&& 1) + ((q2 >>> u) &&& 1) + ((q3 >>> u) &&& 1) + ((q4 >>> u) &&& 1)
            else 0
          let ru :=
            ((r0 >>> u) &&& 1) + ((r1 >>> u) &&& 1) + ((r2 >>> u) &&& 1) + ((r3 >>> u) &&& 1) + ((r4 >>> u) &&& 1)
          bindNat qu fun qu0 =>
          bindNat ru fun ru0 =>
          buildB rest (insertBucket qu0 ru0 (1 <<< u) bs)
      let bs := buildB verts []
      bindNat (orbits4.foldl (fun acc (u4, m4, _) =>
        bindNat acc fun a0 =>
        let qu := if hasM2 then
          ((q0 >>> u4) &&& 1) + ((q1 >>> u4) &&& 1) + ((q2 >>> u4) &&& 1) + ((q3 >>> u4) &&& 1) + ((q4 >>> u4) &&& 1)
          else 0
        let ru :=
          ((r0 >>> u4) &&& 1) + ((r1 >>> u4) &&& 1) + ((r2 >>> u4) &&& 1) + ((r3 >>> u4) &&& 1) + ((r4 >>> u4) &&& 1)
        bindNat qu fun qu0 =>
        bindNat ru fun ru0 =>
        a0 + m4 * evalLeafVertexMode mode bs u4 qu0 ru0) 0) fun inner =>
      let qb := if hasM2 then
        ((m2_0 >>> v1) &&& 1) + ((m2_0 >>> v2) &&& 1) + ((m2_0 >>> v3) &&& 1) + ((m2_0 >>> v4) &&& 1) +
        ((m2_1 >>> v2) &&& 1) + ((m2_1 >>> v3) &&& 1) + ((m2_1 >>> v4) &&& 1) + ((m2_2 >>> v3) &&& 1) +
        ((m2_2 >>> v4) &&& 1) + ((m2_3 >>> v4) &&& 1) else 0
      let rb :=
        ((m3_0 >>> v1) &&& 1) + ((m3_0 >>> v2) &&& 1) + ((m3_0 >>> v3) &&& 1) + ((m3_0 >>> v4) &&& 1) +
        ((m3_1 >>> v2) &&& 1) + ((m3_1 >>> v3) &&& 1) + ((m3_1 >>> v4) &&& 1) + ((m3_2 >>> v3) &&& 1) +
        ((m3_2 >>> v4) &&& 1) + ((m3_3 >>> v4) &&& 1)
      some (inner <<< (56 * (22 * qb + rb)))

structure L3LeafN where
  r3 : Nat
  m3 : Nat
  words3 : List (List Nat)
  orbits4 : List (Nat × Nat × List (Nat × Option Nat))

structure L2NodeL4 where
  r2 : Nat
  m2 : Nat
  words2 : List (List Nat)
  orbits3 : List (Nat × Nat × List (Nat × Option Nat))
  leaves3 : List L3LeafN

def evalL2NodeL4 (prim : Nat → Nat → Nat) (mA : Nat → Nat) (mode : Nat) (useCoset : Bool)
    (v0 v1 r1 nb1 usedC1 : Nat) (node : L2NodeL4) : Option Nat :=
  if !(node.r2 < 2048 && checkStabN prim v0 v1 [r1, node.r2] node.words2) then none
  else
    bindNat (nb1 &&& mA node.r2) fun nb2 =>
    bindNat (usedC1 ||| (1 <<< cidOfN (node.r2 &&& 1023))) fun usedC2 =>
    let canFlip : Nat → Bool :=
      if useCoset then fun u => ((usedC2 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false
    if !checkOrbitTreesN prim node.words2 canFlip nb2 node.orbits3 then none
    else if (node.orbits3.map fun o => (o.1, o.2.1)) != (node.leaves3.map fun l => (l.r3, l.m3)) then none
    else
      let rec go (ls : List L3LeafN) (acc : Nat) : Option Nat :=
        match ls with
        | [] => some (node.m2 * acc)
        | lf :: rest =>
          bindNat acc fun a0 =>
          bindNat (if useCoset then usedC2 ||| (1 <<< cidOfN (lf.r3 &&& 1023)) else 0) fun usedC3 =>
          match evalLeafL4Mode prim mode useCoset usedC3 v0 v1 r1 node.r2 lf.r3 (nb2 &&& mA lf.r3) lf.words3 lf.orbits4 with
          | none => none
          | some v => go rest (a0 + lf.m3 * v)
      go node.leaves3 0

def evalL2ChunkL4 (prim : Nat → Nat → Nat) (mA : Nat → Nat) (mode : Nat) (useCoset : Bool)
    (v0 v1 r1 nb1 usedC1 : Nat) (nodes : List L2NodeL4) : Option Nat :=
  let rec go (cs : List L2NodeL4) (acc : Nat) : Option Nat :=
    match cs with
    | [] => some acc
    | c :: rest =>
      bindNat acc fun a0 =>
      match evalL2NodeL4 prim mA mode useCoset v0 v1 r1 nb1 usedC1 c with
      | none => none
      | some v => go rest (a0 + v)
  go nodes 0

def evalLeafVertexN (m1 m2 m3 : Nat → Nat) (hasM2 : Bool)
    (buckets : List ((Nat × Nat) × Nat)) (u qu ru : Nat) : Nat :=
  bindNat (m1 u) fun u1 =>
  bindNat (if hasM2 then m2 u else 0) fun u2 =>
  bindNat (m3 u) fun u3 =>
  buckets.foldl (evalLeafBucketStep u1 u2 u3 hasM2 qu ru) 0

def evalLeaf2VarN (m1 m2 m3 : Nat → Nat) (hasM2 : Bool)
    (v0 v1 v2 v3 v4 nbMask : Nat) : Nat :=
  bindNat nbMask fun nb =>
  bindNat (if hasM2 then m2 v0 else 0) fun m2_0 =>
  bindNat (if hasM2 then m2 v1 else 0) fun m2_1 =>
  bindNat (if hasM2 then m2 v2 else 0) fun m2_2 =>
  bindNat (if hasM2 then m2 v3 else 0) fun m2_3 =>
  bindNat (if hasM2 then m2 v4 else 0) fun m2_4 =>
  bindNat (m3 v0) fun m3_0 =>
  bindNat (m3 v1) fun m3_1 =>
  bindNat (m3 v2) fun m3_2 =>
  bindNat (m3 v3) fun m3_3 =>
  bindNat (m3 v4) fun m3_4 =>
  bindNat (if hasM2 then nb &&& m2_0 else 0) fun q0 =>
  bindNat (if hasM2 then nb &&& m2_1 else 0) fun q1 =>
  bindNat (if hasM2 then nb &&& m2_2 else 0) fun q2 =>
  bindNat (if hasM2 then nb &&& m2_3 else 0) fun q3 =>
  bindNat (if hasM2 then nb &&& m2_4 else 0) fun q4 =>
  bindNat (nb &&& m3_0) fun r0 =>
  bindNat (nb &&& m3_1) fun r1 =>
  bindNat (nb &&& m3_2) fun r2 =>
  bindNat (nb &&& m3_3) fun r3 =>
  bindNat (nb &&& m3_4) fun r4 =>
  let verts := extractMask2048N nb
  let rec build (xs : List Nat) (vs : List (Nat × Nat × Nat)) (bs : List ((Nat × Nat) × Nat)) :
      List (Nat × Nat × Nat) × List ((Nat × Nat) × Nat) :=
    match xs with
    | [] => (vs, bs)
    | u :: rest =>
      let qu := if hasM2 then
        ((q0 >>> u) &&& 1) + ((q1 >>> u) &&& 1) + ((q2 >>> u) &&& 1) + ((q3 >>> u) &&& 1) + ((q4 >>> u) &&& 1)
        else 0
      let ru :=
        ((r0 >>> u) &&& 1) + ((r1 >>> u) &&& 1) + ((r2 >>> u) &&& 1) + ((r3 >>> u) &&& 1) + ((r4 >>> u) &&& 1)
      bindNat qu fun qu0 =>
      bindNat ru fun ru0 =>
      build rest ((u, qu0, ru0) :: vs) (insertBucket qu0 ru0 (1 <<< u) bs)
  match build verts [] [] with
  | (vs, bs) =>
    bindNat (vs.foldl (fun acc (u, qu, ru) =>
      bindNat acc fun a0 => a0 + evalLeafVertexN m1 m2 m3 hasM2 bs u qu ru) 0) fun inner =>
    let qb := if hasM2 then
      ((m2_0 >>> v1) &&& 1) + ((m2_0 >>> v2) &&& 1) + ((m2_0 >>> v3) &&& 1) + ((m2_0 >>> v4) &&& 1) +
      ((m2_1 >>> v2) &&& 1) + ((m2_1 >>> v3) &&& 1) + ((m2_1 >>> v4) &&& 1) + ((m2_2 >>> v3) &&& 1) +
      ((m2_2 >>> v4) &&& 1) + ((m2_3 >>> v4) &&& 1) else 0
    let rb :=
      ((m3_0 >>> v1) &&& 1) + ((m3_0 >>> v2) &&& 1) + ((m3_0 >>> v3) &&& 1) + ((m3_0 >>> v4) &&& 1) +
      ((m3_1 >>> v2) &&& 1) + ((m3_1 >>> v3) &&& 1) + ((m3_1 >>> v4) &&& 1) + ((m3_2 >>> v3) &&& 1) +
      ((m3_2 >>> v4) &&& 1) + ((m3_3 >>> v4) &&& 1)
    inner <<< (56 * (22 * qb + rb))

structure L2NodeN where
  r2 : Nat
  m2 : Nat
  words2 : List (List Nat)
  orbits3 : List (Nat × Nat × List (Nat × Option Nat))

structure L1NodeN where
  r1 : Nat
  m1 : Nat
  words1 : List (List Nat)
  orbits2 : List (Nat × Nat × List (Nat × Option Nat))
  children2 : List L2NodeN

structure TreeCertN where
  v0 : Nat
  v1 : Nat
  words0 : List (List Nat)
  orbits1 : List (Nat × Nat × List (Nat × Option Nat))
  children1 : List L1NodeN

def evalL2NodeM (prim : Nat → Nat → Nat) (mA : Nat → Nat) (mode : Nat) (useCoset : Bool)
    (v0 v1 r1 nb1 usedC1 : Nat) (node : L2NodeN) : Option Nat :=
  if !(node.r2 < 2048 && checkStabN prim v0 v1 [r1, node.r2] node.words2) then none
  else
    bindNat (nb1 &&& mA node.r2) fun nb2 =>
    bindNat (usedC1 ||| (1 <<< cidOfN (node.r2 &&& 1023))) fun usedC2 =>
    let canFlip : Nat → Bool :=
      if useCoset then fun u => ((usedC2 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false
    if !checkOrbitTreesN prim node.words2 canFlip nb2 node.orbits3 then none
    else
      bindNat (node.orbits3.foldl (fun acc (r3, m3_c, _) =>
        bindNat acc fun a0 =>
        bindNat (if useCoset then usedC2 ||| (1 <<< cidOfN (r3 &&& 1023)) else 0) fun usedC3 =>
        a0 + m3_c * evalLeafMode mode useCoset usedC3 v0 v1 r1 node.r2 r3 (nb2 &&& mA r3)) 0) fun tot =>
      some (node.m2 * tot)

def evalL2ChunkM (prim : Nat → Nat → Nat) (mA : Nat → Nat) (mode : Nat) (useCoset : Bool)
    (v0 v1 r1 nb1 usedC1 : Nat) (nodes : List L2NodeN) : Option Nat :=
  let rec go (cs : List L2NodeN) (acc : Nat) : Option Nat :=
    match cs with
    | [] => some acc
    | c :: rest =>
      bindNat acc fun a0 =>
      match evalL2NodeM prim mA mode useCoset v0 v1 r1 nb1 usedC1 c with
      | none => none
      | some v => go rest (a0 + v)
  go nodes 0

def evalL1NodeM (prim : Nat → Nat → Nat) (mA : Nat → Nat) (mode : Nat) (useCoset : Bool)
    (v0 v1 nb0 usedC0 : Nat) (node : L1NodeN) : Option Nat :=
  if !(node.r1 < 2048 && checkStabN prim v0 v1 [node.r1] node.words1) then none
  else
    bindNat (nb0 &&& mA node.r1) fun nb1 =>
    bindNat (usedC0 ||| (1 <<< cidOfN (node.r1 &&& 1023))) fun usedC1 =>
    let canFlip : Nat → Bool :=
      if useCoset then fun u => ((usedC1 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false
    if !checkOrbitTreesN prim node.words1 canFlip nb1 node.orbits2 then none
    else if (node.orbits2.map fun o => (o.1, o.2.1)) != (node.children2.map fun c => (c.r2, c.m2)) then none
    else
      match evalL2ChunkM prim mA mode useCoset v0 v1 node.r1 nb1 usedC1 node.children2 with
      | none => none
      | some v => some (node.m1 * v)

def evalTreeCertM (prim : Nat → Nat → Nat) (mA : Nat → Nat) (mode : Nat) (useCoset : Bool)
    (cert : TreeCertN) : Option Nat :=
  if !(cert.v0 < 2048 && cert.v1 < 2048 && checkStabN prim cert.v0 cert.v1 [] cert.words0) then none
  else
    bindNat (mA cert.v0 &&& mA cert.v1) fun nb0 =>
    bindNat ((1 <<< cidOfN (cert.v0 &&& 1023)) ||| (1 <<< cidOfN (cert.v1 &&& 1023))) fun usedC0 =>
    let canFlip : Nat → Bool :=
      if useCoset then fun u => ((usedC0 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false
    if !checkOrbitTreesN prim cert.words0 canFlip nb0 cert.orbits1 then none
    else if (cert.orbits1.map fun o => (o.1, o.2.1)) != (cert.children1.map fun c => (c.r1, c.m1)) then none
    else
      let rec go (cs : List L1NodeN) (acc : Nat) : Option Nat :=
        match cs with
        | [] => some acc
        | c :: rest =>
          bindNat acc fun a0 =>
          match evalL1NodeM prim mA mode useCoset cert.v0 cert.v1 nb0 usedC0 c with
          | none => none
          | some v => go rest (a0 + v)
      go cert.children1 0

def evalL2NodeN (prim : Nat → Nat → Nat) (mA m1 m2 m3 : Nat → Nat) (hasM2 useCoset : Bool)
    (v0 v1 r1 nb1 usedC1 : Nat) (node : L2NodeN) : Option Nat :=
  if !(node.r2 < 2048 && checkStabN prim v0 v1 [r1, node.r2] node.words2) then none
  else
    bindNat (nb1 &&& mA node.r2) fun nb2 =>
    bindNat (usedC1 ||| (1 <<< cidOfN (node.r2 &&& 1023))) fun usedC2 =>
    let canFlip : Nat → Bool :=
      if useCoset then fun u => ((usedC2 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false
    if !checkOrbitTreesN prim node.words2 canFlip nb2 node.orbits3 then none
    else
      bindNat (node.orbits3.foldl (fun acc (r3, m3_c, _) =>
        bindNat acc fun a0 =>
        a0 + m3_c * evalLeaf2VarN m1 m2 m3 hasM2 v0 v1 r1 node.r2 r3 (nb2 &&& mA r3)) 0) fun tot =>
      some (node.m2 * tot)

def evalL2ChunkN (prim : Nat → Nat → Nat) (mA m1 m2 m3 : Nat → Nat) (hasM2 useCoset : Bool)
    (v0 v1 r1 nb1 usedC1 : Nat) (nodes : List L2NodeN) : Option Nat :=
  let rec go (cs : List L2NodeN) (acc : Nat) : Option Nat :=
    match cs with
    | [] => some acc
    | c :: rest =>
      bindNat acc fun a0 =>
      match evalL2NodeN prim mA m1 m2 m3 hasM2 useCoset v0 v1 r1 nb1 usedC1 c with
      | none => none
      | some v => go rest (a0 + v)
  go nodes 0

def evalL1NodeN (prim : Nat → Nat → Nat) (mA m1 m2 m3 : Nat → Nat) (hasM2 useCoset : Bool)
    (v0 v1 nb0 usedC0 : Nat) (node : L1NodeN) : Option Nat :=
  if !(node.r1 < 2048 && checkStabN prim v0 v1 [node.r1] node.words1) then none
  else
    bindNat (nb0 &&& mA node.r1) fun nb1 =>
    bindNat (usedC0 ||| (1 <<< cidOfN (node.r1 &&& 1023))) fun usedC1 =>
    let canFlip : Nat → Bool :=
      if useCoset then fun u => ((usedC1 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false
    if !checkOrbitTreesN prim node.words1 canFlip nb1 node.orbits2 then none
    else if (node.orbits2.map fun o => (o.1, o.2.1)) != (node.children2.map fun c => (c.r2, c.m2)) then none
    else
      match evalL2ChunkN prim mA m1 m2 m3 hasM2 useCoset v0 v1 node.r1 nb1 usedC1 node.children2 with
      | none => none
      | some v => some (node.m1 * v)

def evalTreeCertN (prim : Nat → Nat → Nat) (mA m1 m2 m3 : Nat → Nat) (hasM2 useCoset : Bool)
    (cert : TreeCertN) : Option Nat :=
  if !(cert.v0 < 2048 && cert.v1 < 2048 && checkStabN prim cert.v0 cert.v1 [] cert.words0) then none
  else
    bindNat (mA cert.v0 &&& mA cert.v1) fun nb0 =>
    bindNat ((1 <<< cidOfN (cert.v0 &&& 1023)) ||| (1 <<< cidOfN (cert.v1 &&& 1023))) fun usedC0 =>
    let canFlip : Nat → Bool :=
      if useCoset then fun u => ((usedC0 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false
    if !checkOrbitTreesN prim cert.words0 canFlip nb0 cert.orbits1 then none
    else if (cert.orbits1.map fun o => (o.1, o.2.1)) != (cert.children1.map fun c => (c.r1, c.m1)) then none
    else
      let rec go (cs : List L1NodeN) (acc : Nat) : Option Nat :=
        match cs with
        | [] => some acc
        | c :: rest =>
          bindNat acc fun a0 =>
          match evalL1NodeN prim mA m1 m2 m3 hasM2 useCoset cert.v0 cert.v1 nb0 usedC0 c with
          | none => none
          | some v => go rest (a0 + v)
      go cert.children1 0

/-! ### Part 6: Fast Raw-`Nat` 5-Level `O^-(10,2)` Orbit-Tree Evaluator -/

def walkOrbit1024N (reflWs : List Nat) (nbMask : Nat) (r : Nat) (edges : List (Nat × Nat)) : Option (Nat × Nat) :=
  if !(r < 1024 && ((nbMask >>> r) &&& 1) == 1) then none
  else
    let rec go (es : List (Nat × Nat)) (reached : Nat) (cnt : Nat) : Option (Nat × Nat) :=
      match es with
      | [] => some (reached, cnt)
      | (par, gi) :: rest =>
        bindNat reached fun rch =>
        bindNat cnt fun c =>
        if ((rch >>> par) &&& 1) == 0 then none
        else
          match reflWs[gi]? with
          | none => none
          | some w =>
            bindNat (refl10N w par) fun ch =>
            if ((nbMask >>> ch) &&& 1) == 0 || ((rch >>> ch) &&& 1) == 1 then none
            else go rest (rch ||| (1 <<< ch)) (c + 1)
    go edges (1 <<< r) 1

def checkOrbitTrees1024N (reflWs : List Nat) (nbMask : Nat)
    (orbits : List (Nat × Nat × List (Nat × Nat))) : Bool :=
  let rec go (os : List (Nat × Nat × List (Nat × Nat))) (allReached : Nat) : Bool :=
    match os with
    | [] => allReached == nbMask
    | (r, m, edges) :: rest =>
      bindNat allReached fun ar =>
      match walkOrbit1024N reflWs nbMask r edges with
      | none => false
      | some (reached, cnt) =>
        bindNat reached fun rch =>
        if cnt != m || (ar &&& rch) != 0 then false
        else go rest (ar ||| rch)
  go orbits 0

inductive O10TreeN where
  | leaf (r : Nat) (m : Nat)
  | node (r : Nat) (m : Nat) (reflWs : List Nat)
         (orbits : List (Nat × Nat × List (Nat × Nat)))
         (children : List O10TreeN)

def evalO10TreeN (adj : Nat → Nat) (fixed : List Nat) (nbPrev : Nat) : O10TreeN → Option Nat
  | .leaf r m => if r < 1024 then some (m * pop1024 (nbPrev &&& adj r)) else none
  | .node r m reflWs orbits children =>
    if !(r < 1024) then none
    else
      let fixed' := r :: fixed
      if !reflWs.all (fun w => w < 1024 && Q10N w && fixed'.all (fun v => refl10N w v == v)) then none
      else
        bindNat (nbPrev &&& adj r) fun nb =>
        if !checkOrbitTrees1024N reflWs nb orbits then none
        else if (orbits.map fun o => (o.1, o.2.1)) !=
                (children.map fun c => match c with | .leaf rc mc => (rc, mc) | .node rc mc _ _ _ => (rc, mc)) then none
        else
          let rec go (cs : List O10TreeN) (acc : Nat) : Option Nat :=
            match cs with
            | [] => some (m * acc)
            | c :: rest =>
              bindNat acc fun a0 =>
              match evalO10TreeN adj fixed' nb c with
              | none => none
              | some v => go rest (a0 + v)
          go children 0

end RamseyK7
