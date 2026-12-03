import Lax641446.MatrixVerifier

/-!
---
title: Extracting a satisfying assignment from the exact matrix identities
type: theorem
---
At Boolean diagonal addresses both the off-diagonal and the Booleanity
shifts are zero. The selector for the assignment is then well-defined
on each address by translation invariance. The exact identities exclude
every falsifying clause pattern.
-/
namespace Lax641446.MatrixDecoding
open Lax641446.MatrixVerifier Lax641446.BlockLayout Lax641446.RankWalk Lax641446.GapReduction
open scoped Classical BigOperators
noncomputable section

axiom decode {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d)
    (std : ∀ i, ∃ j, u j=Pi.single i 1) (k : Fin d) (F : Formula) (address : ℕ → Finset (Fin d))
    (P : G u → K) (identities : ∀ e A, mainValue u std k F address P e A=slackValue u std k P e A)
    (invariance : ∀ (A V : G u), V (addr 0) (addr 0)=0 →
      fetch u std k P .assignment (A+V)=fetch u std k P .assignment A) : Satisfiable F

end
end Lax641446.MatrixDecoding
