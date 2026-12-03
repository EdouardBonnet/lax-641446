import Lax641446.ClauseOracle

/-!
---
title: Realizing the oracle coordinates in the 101 matrix blocks
type: construction
---
The 9 address and tag blocks use all of their coordinates. Each of the
92 selector blocks uses one designated coordinate. The pencil span
contains every diagonal block. The three data-dependent tag shifts and
every selector are therefore translations in the sampled matrix space.
-/
namespace Lax641446.BlockLayout
open Lax641446.ClauseOracle Lax641446.ClauseInterpolation Lax641446.TagFields Lax641446.OraclePacking
open Lax641446.RankWalk
open scoped Classical BigOperators
noncomputable section
abbrev Groups := (Fin 3 ⊕ (Bool × Fin 3)) ⊕ Name
variable {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d)

abbrev G := Groups → Groups → span u
abbrev AddressBlocks := Fin 3 → Fin 3 → span u
def addr (i : Fin 3) : Groups := .inl (.inl i)
def tag (r : Bool) (i : Fin 3) : Groups := .inl (.inr (r,i))

def coord (k : Fin d) : Addresses (Fin d) ⊕ Name → Groups × Fin d
  | .inl (.inl (i,j)) => (addr i,j)
  | .inl (.inr (r,(i,j))) => (tag r i,j)
  | .inr s => (.inr s,k)

def readMaster (k : Fin d) (A : G u) : Master (Fin d) K :=
  fun i j => (A (coord k i).1 (coord k j).1).val (coord k i).2 (coord k j).2

def addressData (A : G u) : AddressBlocks u := fun i j => A (addr i) (addr j)

def flatten (B : AddressBlocks u) : Lax641446.MinorSlack.Mat (Triple (Fin d)) K :=
  fun i j => (B i.1 j.1).val i.2 j.2

def put (r : Bool) (B : AddressBlocks u) : G u
  | .inl (.inr (a,i)),.inl (.inr (b,j)) => if r=a ∧ r=b then B i j else 0
  | _,_ => 0

def lift (D : Space (Triple (Fin d)) K) : Master (Fin d) K
  | .inl i,.inl j => D i j
  | _,_ => 0

def diag (v : Vec K d) : Mat K d := fun i j => if i=j then v i else 0

axiom diagonal (std : ∀ i, ∃ j, u j=Pi.single i 1) (v : Vec K d) : diag v ∈ span u

def diagBlock (std : ∀ i, ∃ j, u j=Pi.single i 1) (v : Vec K d) : span u :=
  ∑ i, v i • atom u ((std i).choose)

def select (std : ∀ i, ∃ j, u j=Pi.single i 1) (k : Fin d) (s : Name) (p q : Groups) : span u :=
  if p=.inr s ∧ q=.inr s then diagBlock u std (Pi.single k 1) else 0

def offBlocks (std : ∀ i, ∃ j, u j=Pi.single i 1) (T : AddressBlocks u) (i j : Fin 3) : span u :=
  if i=j then T i j - diagBlock u std (fun k => (T i j).val k k) else T i j

def diagonalBlocks (std : ∀ i, ∃ j, u j=Pi.single i 1) (f : K → K) (T : AddressBlocks u) (i j : Fin 3) : span u :=
  if i=j then diagBlock u std (fun k => f ((T i i).val k k)) else 0

axiom positions : Fintype.card Groups=101

axiom selectors (std : ∀ i, ∃ j, u j=Pi.single i 1) (k : Fin d) (s : Name) :
    readMaster u k (select u std k s)=selector s

axiom shifts (std : ∀ i, ∃ j, u j=Pi.single i 1) (T : AddressBlocks u) :
    flatten u (offBlocks u std T)=off (flatten u T) ∧
    flatten u (diagonalBlocks u std (fun x => x-1) T)=diagonalMinus (flatten u T) ∧
    flatten u (diagonalBlocks u std (fun x => x^2-x) T)=diagonalBool (flatten u T)

axiom bank_read (k : Fin d) (r : Bool) (B : AddressBlocks u) :
    readMaster u k (put u r B) = lift (bank r (flatten u B))

def shear (r : Bool) (f : AddressBlocks u → AddressBlocks u) : Equiv.Perm (G u) where
  toFun A := A+put u r (f (addressData u A))
  invFun A := A-put u r (f (addressData u A))
  left_inv A := by
    have h : addressData u (A+put u r (f (addressData u A))) = addressData u A := by
      funext i j; change A _ _ + 0 = _; exact add_zero _
    dsimp only; rw [h,add_sub_cancel_right]
  right_inv A := by
    have h : addressData u (A-put u r (f (addressData u A))) = addressData u A := by
      funext i j; change A _ _ - 0 = _; exact sub_zero _
    dsimp only; rw [h,sub_add_cancel]

end
end Lax641446.BlockLayout
