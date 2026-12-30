import Neighbors.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-!
# From exponentially spaced levels to a uniform power law
-/

noncomputable section
namespace Neighbors

open Finset Filter Topology

open scoped Classical

private theorem level {n A : ℝ} (ha : 1 < A) (hn : A ^ 2 ≤ n) :
    ∃ j : ℕ, (A ^ (3 ^ j : ℕ)) ^ 2 ≤ n ∧ n < (A ^ (3 ^ j : ℕ)) ^ 6 := by
  have hex : ∃ j : ℕ, n < (A ^ (3 ^ j : ℕ)) ^ 2 := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt n ha
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt k (by decide : (1 : ℕ) < 3)
    refine ⟨j, hk.trans_le ?_⟩
    rw [← pow_mul]
    exact pow_le_pow_right₀ ha.le (by omega)
  obtain ⟨j,hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    cases h : Nat.find hex with
    | zero =>
      have := Nat.find_spec hex
      rw [h,pow_zero,pow_one] at this
      exact (hn.not_gt this).elim
    | succ j => exact ⟨j,rfl⟩
  refine ⟨j,le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by omega)),?_⟩
  have hi := Nat.find_spec hex
  rw [hj, pow_succ (3 : ℕ), pow_mul, ← pow_mul] at hi
  exact hi

private theorem power_comparison {A D x : ℝ} {k : ℕ} (ha : 1 < A) (hd : 1 < D)
    (hx : 0 < x) (hbound : x < (A ^ k) ^ 6) :
    let e := Real.log D / (12 * Real.log A)
    (x ^ e) ^ 2 ≤ D ^ k := by
  intro e
  have ha' : 0 < A := by linarith
  have hd' : 0 < D := by linarith
  have hl := Real.log_pos ha
  have he : 0 < e := div_pos (Real.log_pos hd) (by positivity)
  have hlog := Real.log_le_log hx hbound.le
  rw [Real.log_pow, Real.log_pow] at hlog
  have hmul : e * (6 * (k : ℝ) * Real.log A) * 2 = (k : ℝ) * Real.log D := by
    dsimp [e]
    field_simp
    ring
  rw [← Real.rpow_mul_natCast hx.le, Real.rpow_le_iff_le_log hx (pow_pos hd' _), Real.log_pow]
  norm_num at hlog ⊢
  nlinarith [mul_le_mul_of_nonneg_left hlog he.le]

/-- The lower input is an unordered-pair bound, with division performed in the naturals. -/
def Levels (A B : ℝ) : Prop :=
  ∀ j : ℕ, ∃ P : Finset ℂ, (P.card : ℝ) ≤ A ^ (3 ^ j : ℕ) ∧
    B ^ (3 ^ j : ℕ) / 2 ≤ ((total P / 2 : ℕ) : ℝ)

/-- Each level gives examples on a whole interval. The logarithms of the
upper and lower endpoints have ratio three. -/
private theorem at_level {A B : ℝ} (ha : 1 < A) (hb : A < B) (h : Levels A B)
    (n j : ℕ) (hl : (A ^ (3 ^ j : ℕ)) ^ 2 ≤ n) (hh : (n : ℝ) < (A ^ (3 ^ j : ℕ)) ^ 6)
    (hn : 0 < (n : ℝ)) (hbig : 4 ≤ (n : ℝ) ^ (Real.log (B/A) / (12 * Real.log A))) :
    ∃ Q, Rich Q ((n : ℝ) ^ (Real.log (B/A) / (12 * Real.log A))) ∧ Q.card = n := by
  let k : ℕ := 3 ^ j
  let x := (n : ℝ) ^ (Real.log (B/A) / (12 * Real.log A))
  have ha' : 0 < A := by linarith
  have hd : 1 < B / A := (one_lt_div ha').mpr hb
  have hx : 4 ≤ x := hbig
  have hmul : 4 * x ≤ (B/A)^k := by
    have he : x ^ 2 ≤ (B/A)^k := power_comparison ha hd hn hh
    nlinarith
  obtain ⟨P,hP,hE⟩ := h j
  change (P.card : ℝ) ≤ A ^ k at hP
  change B ^ k / 2 ≤ _ at hE
  have htot : 2 * ((total P / 2 : ℕ) : ℝ) ≤ total P := by
    exact_mod_cast (show 2 * (total P / 2) ≤ total P by omega)
  have hgt : 2 * x * P.card < (total P : ℝ) := by
    have hA := pow_pos ha' k
    rw [div_pow, le_div_iff₀ hA] at hmul
    have hh1 := mul_le_mul_of_nonneg_left hP (show 0 ≤ 2 * x by linarith)
    have hh2 : 0 < x * A ^ k := mul_pos (by linarith) hA
    linarith
  obtain ⟨Q,hQ,g⟩ := rich_core hgt
  apply g.pad
  have hbound : (Q.card : ℝ) ≤ A ^ k := le_trans (Nat.cast_le.mpr (card_le_card hQ)) hP
  have hsq : (Q.card : ℝ) ^ 2 ≤ n := le_trans (pow_le_pow_left₀ (by positivity) hbound 2) hl
  exact_mod_cast hsq

/-- Uniform polynomial minimum degree on every sufficiently large vertex set size. -/
theorem uniform_power {A B : ℝ} (ha : 1 < A) (hb : A < B) (h : Levels A B) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ n : ℕ in atTop, ∃ P, Rich P ((n : ℝ) ^ e) ∧ P.card = n := by
  let e := Real.log (B/A) / (12 * Real.log A)
  have hd : 1 < B/A := (one_lt_div (by linarith : 0 < A)).mpr hb
  have he : 0 < e := div_pos (Real.log_pos hd) (mul_pos (by norm_num) (Real.log_pos ha))
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  refine ⟨e,he,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 4),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (A^2)),
    eventually_gt_atTop 0] with n hbig hn hpos
  obtain ⟨j,hl,hh⟩ := level ha hn
  exact at_level ha hb h n j hl hh (by exact_mod_cast hpos) hbig

end Neighbors
