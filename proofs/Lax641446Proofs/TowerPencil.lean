import Lax641446.TowerPencil
import Lax641446.TowerComputedPencil
import Mathlib.Tactic

namespace Lax641446Proofs.TowerPencil
open Lax641446.TowerField Lax641446.TowerGroundSpace Lax641446.TowerZeroCount
open Lax641446.PencilPresentation
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] [CharP F 2]

/--
---
conclusion: Lax641446.TowerPencil.construct
---
Fix an ordering of the field once and apply the verified algorithm
at the least level of degree at least d. Retain the length and
quadratic certificate of the returned pencil.
-/
theorem construct (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (rate μ : ℝ) (room : 2^s+1<Fintype.card F-2^s)
    (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card F-2^s:ℕ))
    (spatial : rate+1/(Fintype.card F:ℝ)≤μ) (mask : 2/((Fintype.card Fˣ:ℝ)-2)≤μ)
    (d : ℕ) (hd : 0<d) :
    ∃ C : Pencil F d μ, C.rate=rate ∧ C.m=(Fintype.card F-2^s)*(2^s)^(Nat.clog (2^s) d) ∧
      C.m<(Fintype.card F-2^s)*(2^s)*d ∧ Lax641446.RankWalk.Pencil C.u rate := by
  obtain ⟨C,h,card,short,walk,_⟩ := Lax641446.TowerComputedPencil.correct
    (Fintype.equivFin F).symm s positive size rate μ room budget spatial mask d hd
  exact ⟨C,h,card,short,walk⟩

end
end Lax641446Proofs.TowerPencil
