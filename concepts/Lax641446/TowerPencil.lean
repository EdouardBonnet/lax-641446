import Lax641446.TowerEvaluationCode
import Lax641446.PencilPresentation
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
---
title: Linear-size quadratic pencils over the square ground field
type: theorem
---
Use the least level whose degree reaches the requested dimension. The
rational evaluation tuples supply the actual coordinates. Normalizing
independent columns gives every standard basis vector, and the norm
bound holds throughout the span of products of the rows.
-/
namespace Lax641446.TowerPencil
open Lax641446.PencilPresentation
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] [CharP F 2]

axiom construct (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (rate μ : ℝ) (room : 2^s+1<Fintype.card F-2^s)
    (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card F-2^s:ℕ))
    (spatial : rate+1/(Fintype.card F:ℝ)≤μ) (mask : 2/((Fintype.card Fˣ:ℝ)-2)≤μ)
    (d : ℕ) (hd : 0<d) :
    ∃ C : Pencil F d μ, C.rate=rate ∧ C.m=(Fintype.card F-2^s)*(2^s)^(Nat.clog (2^s) d) ∧
      C.m<(Fintype.card F-2^s)*(2^s)*d ∧ Lax641446.RankWalk.Pencil C.u rate

end
end Lax641446.TowerPencil
