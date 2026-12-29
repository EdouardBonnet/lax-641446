import Lax641446.ComparisonWriters
import Lax641446Proofs.DemandWriters

namespace Lax641446Proofs.ComparisonWriters
open Lax641446.ScoreKeys Lax641446.KeyWriters Lax641446.GapReduction Lax641446.DemandWriters
open Lax641446.MatrixEncoding Lax641446.TableWriters Lax641446.SeedTables Lax641446.ComparisonTemplates
open Lax641446.ComparisonWriters
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.KeyWriters Lax641446Proofs.SeedTables
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {a R m : ℕ}

private def part (a R m : ℕ) (side : Bool) (j : ℕ) :=
  ∑ t : Outcome a R m, if j=t.val then table ((Fintype.equivFin (Tables a (2*R*m+1))).symm t side) else 0

private theorem part_correct (side : Bool) (j : Outcome a R m) :
    part a R m side j = table ((Fintype.equivFin (Tables a (2*R*m+1))).symm j side) := by
  simp [part,Fin.val_inj]

private def menu (S : Samples a R m) : Menu where
  patterns := S.patterns
  slots := Fintype.card (Tables a (2*R*m+1))
  cell p j := roundedEntry true (1 * (Fintype.card (Tables a (2*R*m+1))+1)) (S.mass p j)

private def seeds (S : Samples a R m) (B : Reader a (2*R*m+1)) (bits : BitString → ℕ)
    (x : BitString) : Seeds where
  count := S.count x
  denominator := S.denominator x
  weight := S.weight x
  pattern := S.pattern x
  key s j :=
    let read side := B.lookup (bits x) (S.query x s side) (part a R m side j)
    read true + B.size (bits x)*read false

private theorem programs (S : Samples a R m) (B : Reader a (2*R*m+1))
    (bits : BitString → ℕ) (ht : Polytime id unary bits) : Programs (seeds S B bits) := by
  refine ⟨S.count_time,S.den_time,S.weight_time,S.pattern_time,?_⟩
  apply indexed_two
  intro x i j hx hi hj
  have hb := (unary_of_machine ht).comp hx
  have count := unary_of_machine (B.count_time _ (machine_of_unary hb))
  have read (side : Bool) : UnaryFn (fun z =>
      B.lookup (bits (x z)) (S.query (x z) (i z) side) (part a R m side (j z))) := by
    apply unary_of_machine
    apply B.lookup_time _ _ _ (machine_of_unary hb)
    · exact fun t => machine_of_unary (call1 (S.query_time side t) hx hi)
    · apply machine_of_unary
      unfold part
      apply finite_sum
      intro t
      exact UnaryFn.ite (FPPred.eq hj (UnaryFn.const t.val)) (UnaryFn.const _) (UnaryFn.const 0)
  exact (read true).add (count.mul (read false))

/--
---
conclusion: Lax641446.ComparisonWriters.compile
---
The fixed joint outcome determines both local table numbers. Apply the
same semantic numbering on the two query lists and combine the numbers
in row-major order. The finite menu stores the integer ceiling of each
joint mass at the prescribed denominator, leaving the seed weights
outside the rounding operation.
-/
theorem compile (S : Samples a R m) (B : Reader a (2*R*m+1)) (hm : 0<m)
    (bits : BitString → ℕ) (ht : Polytime id unary bits) :
    ∃ (M : Menu) (P : BitString → Seeds), Programs P ∧
      ∀ {b : ℕ} (U : Scheme b a) (x : BitString), bits x = b → Lax641446.ComparisonWriters.Reads S x U →
        Presents (P x) M (template (coding B hm b) U).experiment 1 true := by
  refine ⟨menu S,seeds S B bits,programs S B bits ht,?_⟩
  intro b U x hb h
  refine ⟨h.count,rfl,h.positive,h.weights,?_,?_⟩
  · intro s j
    have read (side : Bool) : B.lookup (bits x) (S.query x s side) (part a R m side j) =
        (B.number b (Lax641446.ComparisonTemplates.index (U.names s side)
          ((Fintype.equivFin (Tables a (2*R*m+1))).symm j side))).val := by
      rw [part_correct side (show Outcome a R m from j),hb,funext (h.query s side)]
      exact B.correct _ _ _
    simp only [seeds]
    rw [read true,read false,hb]
    rfl
  · intro s j
    obtain ⟨p,eq,mass⟩ := h.entries s
    change (menu S).entry (S.pattern x s) j = _
    rw [eq,Lax641446Proofs.DemandWriters.cell (menu S) p j]
    change roundedEntry true _ (S.mass p j) = _
    rw [mass]
    rfl

end
end Lax641446Proofs.ComparisonWriters
