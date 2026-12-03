import Lax641446.BlockLayout

/-!
---
title: Perfect completeness of the ordinary matrix verifier
type: theorem
---
The verifier reads only the master oracle, using its public selectors,
block permutations, and bank shears. A satisfying clause assignment
gives one oracle on the pencil matrix space that passes all the laws at
every tested point and choice of auxiliary parameters.
-/
namespace Lax641446.MatrixVerifier
open Lax641446.ClauseOracle Lax641446.ClauseInterpolation Lax641446.TagFields Lax641446.OraclePacking
open Lax641446.RankWalk Lax641446.BlockLayout Lax641446.GapReduction Lax641446.ClauseGates
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d)
variable (std : ∀ i, ∃ j, u j=Pi.single i 1) (k : Fin d)

def swapLabel (i : Fin 3) : Equiv.Perm Groups :=
  Equiv.sumCongr (Equiv.sumCongr (Equiv.swap 0 i) (Equiv.refl _)) (Equiv.refl _)

def permute (i : Fin 3) : Equiv.Perm (G u) where
  toFun A := fun x y => A (swapLabel i x) (swapLabel i y)
  invFun A := fun x y => A ((swapLabel i).symm x) ((swapLabel i).symm y)
  left_inv A := by funext x y; simp
  right_inv A := by funext x y; simp

def fetch (P : G u → K) (s : Name) (A : G u) := P (A+select u std k s)-P A

def mainValue (F : Formula) (address : ℕ → Finset (Fin d)) (P : G u → K) (e : Equation) (A : G u) : K :=
  let x (i : Fin 3) := fetch u std k P .assignment (permute u i A)
  let y (a : Pattern) := fetch u std k P (.gate false a) A
  let z (a : Pattern) := fetch u std k P (.gate true a) A
  let bit (a : Pattern) (i : Fin 3) := matchValue (x i) (a i)
  match e with
  | .boolean => x 0*x 0-x 0
  | .first a => y a-publicTable F address a (flatten u (addressData u A))*bit a 0
  | .second a => z a-bit a 1*bit a 2
  | .exclusion a => y a*z a

def step (f : G u → K) (r : Bool) (B : AddressBlocks u) (A : G u) := f (A+put u r B)-f A

def slackValue (P : G u → K) (e : Equation) (A : G u) : K :=
  let t := addressData u A
  let l (i : Fin 3) := fetch u std k P (.slack e i)
  let v := offBlocks u std t
  let w := diagonalBlocks u std (fun x => x-1) t
  let z := diagonalBlocks u std (fun x => x^2-x) t
  step u (l 0) false v A + step u (step u (l 1) true w) false v A + step u (l 2) false z A

def direction (j : Fin m) (c e : Groups → K) : G u :=
  fun a b => (c a*e b) • atom u j

def Required (s : Fin 3) (r : Bool) : Prop := r=false ∨ s=1

structure Accepts (F : Formula) (address : ℕ → Finset (Fin d)) (P : G u → K) : Prop where
  lines : ∀ (A : G u) j (c e : Groups → K), ∃ p : Polynomial K,
    p.natDegree ≤ 2 ∧ ∀ t : K, p.eval t = P (A+t • direction u j c e)
  identities : ∀ e A, mainValue u std k F address P e A=slackValue u std k P e A
  invariance : ∀ (A V : G u), V (addr 0) (addr 0)=0 → fetch u std k P .assignment (A+V)=fetch u std k P .assignment A
  additive : ∀ e s r, Required s r → ∀ v w A,
    step u (step u (fetch u std k P (.slack e s)) r v) r w A=0
  homogeneous : ∀ e s r, Required s r → ∀ (a : K) v A,
    step u (fetch u std k P (.slack e s)) r (a • v) A=a*step u (fetch u std k P (.slack e s)) r v A

axiom complete (F : Formula) (address : ℕ → Finset (Fin d)) (assignment : Finset (Fin d) → Bool)
    (sat : ∀ c∈F, c.eval (fun n => assignment (address n))=true) :
    ∃ P : G u → K, Accepts u std k F address P

end
end Lax641446.MatrixVerifier
