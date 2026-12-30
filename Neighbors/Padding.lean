import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Exact cardinalities with a prescribed minimum number of unit neighbors
-/

noncomputable section
namespace Neighbors

open Finset Filter Topology

open scoped Classical

/-- The unit neighbors of a point in a planar configuration. -/
def hits (P : Finset ℂ) (z : ℂ) : Finset ℂ := P.filter (fun w => dist z w = 1)

/-- Every point has at least `d` unit neighbors. Nonemptiness excludes vacuity. -/
def Rich (P : Finset ℂ) (d : ℝ) : Prop :=
  P.Nonempty ∧ ∀ z ∈ P, d ≤ ((hits P z).card : ℝ)

variable {P Q : Finset ℂ} {d : ℝ}

theorem Rich.union (h : Rich P d) (g : Rich Q d) : Rich (P ∪ Q) d := by
  refine ⟨h.1.mono subset_union_left, fun z hz => ?_⟩
  rcases mem_union.mp hz with hP | hQ
  · exact (h.2 z hP).trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ subset_union_left)))
  · exact (g.2 z hQ).trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ subset_union_right)))

theorem Rich.shift (h : Rich P d) (c : ℂ) : Rich (P.image (· + c)) d := by
  refine ⟨h.1.image _, ?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  apply (h.2 x hx).trans
  apply Nat.cast_le.mpr
  calc
    _ = ((hits P x).image (· + c)).card := (card_image_of_injective _ (add_left_injective c)).symm
    _ ≤ _ := by
      apply card_le_card
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      obtain ⟨ha,hxa⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ ha, by simpa only [dist_add_right] using hxa⟩

private def lex (x : ℂ) : ℝ ×ₗ ℝ := toLex (x.re, x.im)

private lemma touch {x a y b : ℂ} (hx : lex x ≤ lex a) (hy : lex b ≤ lex y)
    (he : y + (a - b) = x) : x = a := by
  have hxr := Prod.Lex.toLex_le_toLex'.mp hx
  have hyr := Prod.Lex.toLex_le_toLex'.mp hy
  change x.re ≤ a.re ∧ (x.re = a.re → x.im ≤ a.im) at hxr
  change b.re ≤ y.re ∧ (b.re = y.re → b.im ≤ y.im) at hyr
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [Complex.add_re, Complex.sub_re] at hr
  simp only [Complex.add_im, Complex.sub_im] at hi
  have ex : x.re = a.re := by linarith [hxr.1,hyr.1]
  have ey : b.re = y.re := by linarith
  exact Complex.ext ex (by linarith [hxr.2 ex, hyr.2 ey])

/-- A translation realizes either no intersection or a single point of intersection. -/
private lemma place (hP : P.Nonempty) (hQ : Q.Nonempty) (r : ℕ) (hr : r ≤ 1) :
    ∃ c : ℂ, (P ∩ Q.image (· + c)).card = r := by
  obtain ⟨a, ha, hmax⟩ := P.exists_max_image lex hP
  obtain ⟨b, hb, hmin⟩ := Q.exists_min_image lex hQ
  rcases Nat.eq_zero_or_pos r with rfl | hp
  · refine ⟨a - b + 1, card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
    intro x hx
    obtain ⟨hx,hm⟩ := mem_inter.mp hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hm
    have hx' : x.re ≤ a.re := (Prod.Lex.toLex_le_toLex'.mp (hmax x hx)).1
    have hy' : b.re ≤ y.re := (Prod.Lex.toLex_le_toLex'.mp (hmin y hy)).1
    have e := congrArg Complex.re he
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at e
    linarith
  · have eq : r = 1 := by omega
    refine ⟨a - b, eq ▸ card_eq_one.mpr ⟨a, ?_⟩⟩
    ext x
    rw [mem_singleton, mem_inter, mem_image]
    constructor
    · rintro ⟨hx,y,hy,he⟩
      exact touch (hmax x hx) (hmin y hy) he
    · rintro rfl
      exact ⟨ha,b,hb,by abel⟩

private lemma add_copy (h : Rich P d) (g : Rich Q d) (r : ℕ) (hr : r ≤ 1) :
    ∃ U, Rich U d ∧ U.card + r = P.card + Q.card := by
  obtain ⟨c,hc⟩ := place h.1 g.1 r hr
  refine ⟨_, h.union (g.shift c), ?_⟩
  rw [← hc, card_union_add_card_inter, card_image_of_injective _ (add_left_injective c)]

private lemma copies (h : Rich P d) (m i : ℕ) (hi : i ≤ m) :
    ∃ Q, Rich Q d ∧ Q.card = P.card + m * (P.card - 1) + i := by
  induction m generalizing i with
  | zero =>
    have := Nat.eq_zero_of_le_zero hi
    exact ⟨P, h, by simp [this]⟩
  | succ m ih =>
    have hp := card_pos.mpr h.1
    rw [Nat.succ_mul]
    cases i with
    | zero =>
      obtain ⟨Q,hQ,eq⟩ := ih 0 (by omega)
      obtain ⟨U,hU,hu⟩ := add_copy hQ h 1 le_rfl
      exact ⟨U,hU,by omega⟩
    | succ i =>
      obtain ⟨Q,hQ,eq⟩ := ih i (by omega)
      obtain ⟨U,hU,hu⟩ := add_copy hQ h 0 (by omega)
      exact ⟨U,hU,by omega⟩

/-- A k-point example works at *every* size at least k², keeping the same threshold. -/
theorem Rich.pad (h : Rich P d) (n : ℕ) (hn : P.card ^ 2 ≤ n) :
    ∃ Q, Rich Q d ∧ Q.card = n := by
  have hp := card_pos.mpr h.1
  by_cases h1 : P.card = 1
  · obtain ⟨Q,hQ,eq⟩ := copies h (n-1) (n-1) le_rfl
    simp [h1] at hn eq
    exact ⟨Q,hQ,by omega⟩
  let k := P.card - 1
  have hpos : 0 < k := by unfold k; omega
  have hk : k + 1 = P.card := by unfold k; omega
  have he : P.card ^ 2 = k * k + P.card + k := by
    rw [← hk]
    ring
  have hle : k ≤ (n - P.card) / k := by
    apply (Nat.le_div_iff_mul_le hpos).2
    omega
  have hm := Nat.mod_lt (n - P.card) hpos
  obtain ⟨Q,hQ,eq⟩ := copies h _ _ (le_trans hm.le hle)
  have ht := Nat.div_add_mod (n-P.card) k
  change Q.card = P.card + (n-P.card)/k * k + (n-P.card)%k at eq
  rw [Nat.mul_comm] at ht
  have : P.card ≤ n := by omega
  exact ⟨Q,hQ,by omega⟩

end Neighbors
