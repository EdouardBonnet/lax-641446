import Lax641446.DemandWriters
import Lax641446Proofs.KeyWriters
import Lax641446Proofs.SeedTables

namespace Lax641446Proofs.DemandWriters
open Lax641446.ScoreKeys Lax641446.KeyWriters Lax641446.GapReduction Lax641446.ScoreCells
open Lax641446.MatrixEncoding Lax641446.TableWriters Lax641446.SeedTables Lax641446.DemandWriters
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.KeyWriters Lax641446Proofs.SeedTables
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k b d a R m n : ℕ}

private def patternIndex (k n : ℕ) (v : Fin n → ℕ) :=
  ∑ p : Lax641446.DemandTemplate.Pattern k n,
    if ∀ j, v j = code (p j) then (Fintype.equivFin _ p).val else 0

private theorem pattern_exact (p : Lax641446.DemandTemplate.Pattern k n) :
    patternIndex k n (fun j => code (p j)) = (Fintype.equivFin _ p).val := by
  have eq (q : Lax641446.DemandTemplate.Pattern k n) : (∀ j, code (p j) = code (q j)) ↔ p=q := by
    simp [code,Fin.val_inj,funext_iff]
  simp only [patternIndex,eq,Finset.sum_ite_eq,Finset.mem_univ,if_true]

private theorem pattern_fp {v : BitString → Fin n → ℕ} (k : ℕ)
    (hv : ∀ j, UnaryFn (fun z => v z j)) :
    UnaryFn (fun z => patternIndex k n (v z)) := by
  unfold patternIndex
  apply finite_sum
  intro p
  exact UnaryFn.ite (finite_all fun j => FPPred.eq (hv j) (UnaryFn.const _)) (UnaryFn.const _) (UnaryFn.const 0)

private def digit (D : Draws k) (x : BitString) (s j : ℕ) := s / (D.count x)^j % D.count x

private def query (D : Draws k) (n a : ℕ) (x : BitString) (s : ℕ) (i : Fin a) :=
  if h : i.val < n*k then
    let j := finProdFinEquiv.symm (⟨i.val,h⟩ : Fin (n*k))
    D.query x (digit D x s j.1) j.2
  else 0

private def product (D : Draws k) (n : ℕ) (B : Reader a (2*R*m+1)) (x : BitString) : Seeds where
  count := (D.count x)^n
  denominator := (D.count x)^n
  weight _ := 1
  pattern s := patternIndex k n (fun j => D.test x (digit D x s j))
  key s j := B.lookup (D.bits x) (query D n a x s) j

private theorem digit_fp (D : Draws k) {x : BitString → BitString} {s : BitString → ℕ}
    (hx : x ∈ FP) (hs : UnaryFn s) (j : ℕ) : UnaryFn (fun z => digit D (x z) (s z) j) := by
  have count := (unary_of_machine D.count_time).comp hx
  exact (hs.div (power count j)).mod count

private theorem query_fp (D : Draws k) {x : BitString → BitString} {s : BitString → ℕ}
    (hx : x ∈ FP) (hs : UnaryFn s) (n : ℕ) (i : Fin a) :
    UnaryFn (fun z => query D n a (x z) (s z) i) := by
  by_cases h : i.val<n*k
  · simp only [query,dif_pos h]
    let j := finProdFinEquiv.symm (⟨i.val,h⟩ : Fin (n*k))
    exact call1 (D.query_time j.2) hx (digit_fp D hx hs j.1)
  · simp only [query,dif_neg h]
    exact UnaryFn.const 0

private theorem product_fp (D : Draws k) (n : ℕ) (B : Reader a (2*R*m+1)) :
    Programs (product D n B) := by
  have count := machine_of_unary (power (unary_of_machine D.count_time) n)
  refine ⟨count,count,indexed_one (fun _ _ => UnaryFn.const 1),?_,?_⟩
  · apply indexed_one
    intro x s hx hs
    exact pattern_fp (v:=fun z j => D.test (x z) (digit D (x z) (s z) j)) k
      (fun j => call1 D.test_time hx (digit_fp D hx hs j))
  · apply indexed_two
    intro x s j hx hs hj
    exact unary_of_machine (B.lookup_time _ (fun z => query D n a (x z) (s z)) _
      (machine_of_unary ((unary_of_machine D.bits_time).comp hx))
      (fun i => machine_of_unary (query_fp D hx hs n i)) (machine_of_unary hj))

private def menu (k : ℕ) (ss : List ℝ) (B : Reader a (2*R*m+1)) (hm : 0<m) (fit : ss.length*k≤a) : Menu :=
  let X := (Lax641446.DemandTemplate.template (coding B hm 0) ss (Nat.zero_lt_one)
    (fun _ => blank 0 k) fit).experiment
  ⟨X.patterns,X.slots,fun p j => roundedEntry false (X.denominator (10^6)) (X.entry p j)⟩

theorem cell (M : Menu) (p : Fin M.patterns) (j : Fin M.slots) :
    M.entry p j = M.cell p j := by
  simp [Menu.entry,Fin.val_inj,ite_and]

private theorem digit_eq (D : Draws k) (x : BitString) (draw : Fin d → Program b k)
    (h : Reads D x draw) (s : Fin (Fintype.card (Lax641446.DemandTemplate.Seeds d n))) (j : Fin n) :
    digit D x s j = (Lax641446.DemandTemplate.decodeSeed d n s j).val := by
  rw [digit,h.count]
  rfl

private theorem query_eq (D : Draws k) (x : BitString) (draw : Fin d → Program b k)
    (h : Reads D x draw) (s : Fin (Fintype.card (Lax641446.DemandTemplate.Seeds d n))) :
    query D n a x s = fun i =>
      name ((Lax641446.DemandTemplate.names (a:=a) draw (Lax641446.DemandTemplate.decodeSeed d n s)) i) := by
  funext i
  unfold query Lax641446.DemandTemplate.names
  split
  · simp only [digit_eq D x draw h s,h.query]
  · rw [name,←finSuccEquiv_zero,Equiv.symm_apply_apply]; rfl

/--
---
conclusion: Lax641446.DemandWriters.compile
---
Decode the seed as a tuple of independent draws by division and
remainder. The fixed list of truth tables selects the row of the
amplitude integral. Pad the concatenated names with zeros and read
the column as a local grid table. The key reader now returns exactly
the key used in the demand experiment. Every seed has numerator 1.
-/
theorem compile (D : Draws k) (ss : List ℝ) (B : Reader a (2*R*m+1)) (hm : 0<m)
    (fit : ss.length*k≤a) :
    ∃ (M : Menu) (S : BitString → Seeds), Programs S ∧
      M.slots = Fintype.card (RowTable a (2*R*m+1)) ∧
      ∀ {b d : ℕ} (hd : 0<d) (draw : Fin d → Program b k) (x : BitString), Reads D x draw →
        Presents (S x) M (Lax641446.DemandTemplate.template (coding B hm b) ss hd draw fit).experiment (10^6) false := by
  let M := menu k ss B hm fit
  refine ⟨M,product D ss.length B,product_fp D ss.length B,rfl,?_⟩
  intro b d hd draw x h
  have count : (D.count x)^ss.length = Fintype.card (Lax641446.DemandTemplate.Seeds d ss.length) := by
    simp only [h.count,Lax641446.DemandTemplate.Seeds,Fintype.card_fun,Fintype.card_fin]
  refine ⟨count,rfl,?_,?_,?_,?_⟩
  · change 0 < D.count x ^ ss.length
    rw [h.count]; exact pow_pos hd _
  · intro s
    change (1:ℚ)/_ = (↑(1:ℕ):ℚ)/↑((D.count x)^ss.length)
    rw [count,Nat.cast_one]
  · intro s j
    change B.lookup (D.bits x) (query D ss.length a x s) j.val = _
    rw [h.bits,query_eq D x draw h s]
    let t := (Fintype.equivFin (RowTable a (2*R*m+1))).symm j
    have tj : table t = j.val := by simp [table,t]
    rw [←tj,B.correct]
    rfl
  · intro s j
    let p : Lax641446.DemandTemplate.Pattern k ss.length :=
      fun i => (draw (Lax641446.DemandTemplate.decodeSeed d ss.length s i)).test
    have eq : (product D ss.length B x).pattern s = (Fintype.equivFin _ p).val := by
      change patternIndex k ss.length (fun i => D.test x (digit D x s i)) = _
      simp only [digit_eq D x draw h s,h.test]
      exact pattern_exact p
    rw [eq,cell M (Fintype.equivFin _ p) j]
    rfl
end
end Lax641446Proofs.DemandWriters
