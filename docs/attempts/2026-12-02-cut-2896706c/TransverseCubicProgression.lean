import Mathlib

/-!
# A vanishing subfamily of the transverse cubic eight-variable count

The filter in `frozen_filter_card_zero` is premise 3 of
`Conjectures.Cuts.Cut353b73fd9c84576c99946c1b` in `CGandGameEngineLearner/goldbach-proofs`,
commit `606e61bb37160ee9d0b41345a8dec8fc68fe31e0`, lines 29–50.
The Taylor estimates extend the toolkit's `CubicShortInterval.lean` (PR #75).
The residue spacing is the additional arithmetic constraint.

Run `lake env lean /absolute/path/to/TransverseCubicProgression.lean` from an
upstream `lean/` checkout with Lean v4.36.0 and its pinned Mathlib.
-/

open scoped BigOperators
open Finset
namespace TransverseCubicProgression

private def slope (P : Polynomial ℤ) (R : ℤ) : ℤ :=
  3 * P.coeff 3 * R^2 + 2 * P.coeff 2 * R + P.coeff 1

private def quadratic (P : Polynomial ℤ) (R : ℤ) : ℤ :=
  3 * P.coeff 3 * R + P.coeff 2

private theorem translated (P : Polynomial ℤ) (hP : P.natDegree = 3) (R u : ℤ) :
    P.eval (R + u) = P.eval R + slope P R * u +
      quadratic P R * u^2 + P.coeff 3 * u^3 := by
  rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega),
      Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    slope, quadratic]
  ring

private theorem diff_bound {r : ℕ} (H : ℕ) (x y : Fin r → ℤ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ (H : ℤ)) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ (H : ℤ)) (j : ℕ) :
    |(∑ i, x i ^ j) - ∑ i, y i ^ j| ≤ (r : ℤ) * (H : ℤ)^j := by
  have bounds (u : Fin r → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ (H : ℤ)) :
      0 ≤ ∑ i, u i^j ∧ ∑ i, u i^j ≤ (r : ℤ)*(H : ℤ)^j := by
    constructor
    · exact Finset.sum_nonneg fun i _ => pow_nonneg (hu i).1 _
    · calc
        _ ≤ ∑ _i : Fin r, (H : ℤ)^j :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hu i).1 (hu i).2 _
        _ = _ := by simp
  obtain ⟨hx0,hx1⟩ := bounds x hx
  obtain ⟨hy0,hy1⟩ := bounds y hy
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem defect_spacing {d : ℕ} (hd : 0 < d) (L x : ℤ)
    (hx : (d : ℤ) ∣ x) (hLx : (d : ℤ)^2 ∣ L*x) :
    ((d : ℤ) * (d / (Int.gcd (d:ℤ) L) : ℕ)) ∣ x := by
  let g := Int.gcd (d : ℤ) L
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_left L (by exact_mod_cast hd.ne')
  have hgd : g ∣ d := by
    exact_mod_cast (Int.gcd_dvd_left (d:ℤ) L)
  have hfactor : (d : ℤ) = (g : ℤ) * (d/g:ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hgd).symm
  obtain ⟨k,hk⟩ := hx
  obtain ⟨t,ht⟩ := hLx
  have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have heq : L*k = d*t := by
    apply mul_left_cancel₀ hd'
    calc
      (d:ℤ) * (L*k) = L*x := by rw [hk]; ring
      _ = _ := by rw [ht]; ring
  let A := Int.gcdA (d:ℤ) L
  let B := Int.gcdB (d:ℤ) L
  have hbez : (g:ℤ) = (d:ℤ)*A + L*B := Int.gcd_eq_gcd_ab _ _
  have h₁ : (g:ℤ)*k = (d:ℤ)*(A*k+B*t) := by
    rw [hbez]
    linear_combination B * heq
  have h₂ : k = (d/g:ℕ)*(A*k+B*t) := by
    apply mul_left_cancel₀ (by exact_mod_cast hg.ne' : (g:ℤ) ≠ 0)
    calc
      _ = _ := h₁
      _ = _ := by nth_rw 1 [hfactor]; ring
  refine ⟨A*k+B*t, ?_⟩
  calc
    x = (d:ℤ)*k := hk
    _ = _ := by nth_rw 1 [h₂]; ring

private theorem same_linear_sum (P : Polynomial ℤ) (hP : P.natDegree = 3) {r : ℕ} (R H d : ℕ) (hd : 0 < d)
    (hgap : |quadratic P R| * ((r : ℤ) * (H : ℤ)^2) + |P.coeff 3| * ((r : ℤ) * (H : ℤ)^3) <
      |slope P R| * ((d : ℤ)*(d / Int.gcd (d : ℤ) (slope P R) : ℕ)))
    (x y : Fin r → ℤ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ (H : ℤ))
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ (H : ℤ))
    (hxd : ∀ i, (d : ℤ) ∣ x i) (hyd : ∀ i, (d : ℤ) ∣ y i)
    (h : (∑ i, P.eval ((R : ℤ) + x i)) = ∑ i, P.eval ((R : ℤ) + y i)) :
    (∑ i, x i) = ∑ i, y i := by
  let d₁ := (∑ i, x i) - ∑ i, y i
  let d₂ := (∑ i, x i^2) - ∑ i, y i^2
  let d₃ := (∑ i, x i^3) - ∑ i, y i^3
  have heq : slope P R * d₁ = -(quadratic P R * d₂ + P.coeff 3 * d₃) := by
    simp_rw [translated P hP] at h
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    dsimp [d₁, d₂, d₃]
    linear_combination h
  by_contra hne
  have ddiv (j : ℕ) : (d : ℤ)^j ∣ (∑ i, x i^j) - ∑ i, y i^j :=
    dvd_sub (Finset.dvd_sum fun i _ => pow_dvd_pow_of_dvd (hxd i) j)
      (Finset.dvd_sum fun i _ => pow_dvd_pow_of_dvd (hyd i) j)
  have h₁ : (d : ℤ) ∣ d₁ := by simpa [d₁] using ddiv 1
  have h₂ : (d : ℤ)^2 ∣ d₂ := ddiv 2
  have h₃ : (d : ℤ)^2 ∣ d₃ :=
    (pow_dvd_pow (d:ℤ) (by decide : 2 ≤ 3)).trans (ddiv 3)
  have hL : (d : ℤ)^2 ∣ slope P R * d₁ := by
    rw [heq]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right h₃ _))
  have hspace := defect_spacing hd (slope P R) d₁ h₁ hL
  have hne' : d₁ ≠ 0 := sub_ne_zero.mpr hne
  have hlower : (d : ℤ)*(d / Int.gcd (d:ℤ) (slope P R) : ℕ) ≤ |d₁| := by
    have hnat := Int.natAbs_le_of_dvd_ne_zero hspace hne'
    have hcast := (Int.ofNat_le.mpr hnat)
    simpa only [Int.natCast_natAbs, abs_of_nonneg (show 0 ≤ (d : ℤ)*(d / Int.gcd (d : ℤ) (slope P R) : ℕ) by positivity)] using hcast
  have hb : |slope P R| * ((d:ℤ)*(d / Int.gcd (d:ℤ) (slope P R) : ℕ)) ≤
      |quadratic P R| * ((r : ℤ) * (H : ℤ)^2) + |P.coeff 3| * ((r : ℤ) * (H : ℤ)^3) := calc
    _ ≤ |slope P R| * |d₁| := mul_le_mul_of_nonneg_left hlower (abs_nonneg _)
    _ = |quadratic P R * d₂ + P.coeff 3 * d₃| := by rw [← abs_mul, heq, abs_neg]
    _ ≤ |quadratic P R| * |d₂| + |P.coeff 3| * |d₃| := by
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (diff_bound H x y hx hy 2) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (diff_bound H x y hx hy 3) (abs_nonneg _))
  exact (not_lt_of_ge hb hgap)

/-- An equal sum of cubic values has zero linear defect if its residue lattice
is coarser than the range allowed by Taylor expansion. The data can be chosen
for each pair of tuples independently of the ambient support. -/
theorem collision_linear_sum (P : Polynomial ℤ) (hP : P.natDegree = 3) {r : ℕ}
    (R H d : ℕ) (hd : 0 < d) (x y : Fin r → ℕ)
    (hx : ∀ i, R ≤ x i ∧ x i ≤ R + H ∧ (d : ℤ) ∣ (x i : ℤ) - R)
    (hy : ∀ i, R ≤ y i ∧ y i ≤ R + H ∧ (d : ℤ) ∣ (y i : ℤ) - R)
    (hgap : |3 * P.coeff 3 * R + P.coeff 2| * ((r:ℤ) * (H:ℤ)^2) +
       |P.coeff 3| * ((r:ℤ) * (H:ℤ)^3) <
       |3 * P.coeff 3 * (R:ℤ)^2 + 2 * P.coeff 2 * R + P.coeff 1| *
         ((d:ℤ)*(d / Int.gcd (d:ℤ) (3 * P.coeff 3 * (R:ℤ)^2 + 2 * P.coeff 2 * R + P.coeff 1) : ℕ)))
    (hw : (∑ i, P.eval (x i : ℤ)) = ∑ i, P.eval (y i : ℤ)) :
    (∑ i, (x i : ℤ)) = ∑ i, (y i : ℤ) := by
  let u (f : Fin r → ℕ) (i : Fin r) : ℤ := (f i : ℤ) - R
  have hwin (f : Fin r → ℕ) (h : ∀ i, R ≤ f i ∧ f i ≤ R + H ∧ (d:ℤ) ∣ (f i : ℤ) - R)
      (i : Fin r) : 0 ≤ u f i ∧ u f i ≤ H := by
    have := h i
    dsimp [u]
    omega
  have hweight : (∑ i, P.eval ((R:ℤ) + u x i)) = ∑ i, P.eval ((R:ℤ) + u y i) := by
    simpa [u] using hw
  have hlin := same_linear_sum P hP R H d hd hgap _ _ (hwin x hx) (hwin y hy)
    (fun i => (hx i).2.2) (fun i => (hy i).2.2) hweight
  simpa [u, Finset.sum_sub_distrib] using hlin

/-- Number of tuples passing every transverse filter in the third premise of the frozen cut. -/
noncomputable def frozenCount (P : Polynomial ℤ) (A : Finset ℕ) (M : ℕ) (ε : ℝ) : ℕ :=
    let B := Fintype.piFinset (fun _ : Fin 4 => A)
    let f := fun n : ℕ => P.eval (n : ℤ)
    let W := fun x : Fin 4 → ℕ => ∑ i, f (x i)
    let D := fun (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (i j k l : Fin 4) =>
      (((z.1 i : ℤ) - z.2 k) - ((z.1 j : ℤ) - z.2 l)).natAbs
    ((B.product B).filter (fun z => W z.1 = W z.2 ∧
      (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l →
        z.1 i + z.1 j ≠ z.2 k + z.2 l ∧ z.1 i ^ 2 + z.1 j ^ 2 ≠ z.2 k ^ 2 + z.2 l ^ 2) ∧
      (∀ i j : Fin 4, f (z.1 i) ≠ f (z.2 j)) ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l → f (z.1 i) + f (z.1 j) ≠ f (z.2 k) + f (z.2 l)) ∧
      (M : ℝ) ^ (ε / 2) < ((∑ i, (z.1 i : ℤ)) - ∑ i, (z.2 i : ℤ)).natAbs ∧
      ∀ i j k l : Fin 4, i ≠ j → k ≠ l → (M : ℝ) ^ (ε / 3) < (D z i j k l : ℝ))).card

/-- The cardinality of the exact frozen filter is zero for any support in
the specified interval and residue class. This also applies when the
difference set of the two-fold sumset is large. -/
theorem frozen_filter_card_zero (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (R H d : ℕ) (hd : 0 < d) (A : Finset ℕ)
    (hA : ∀ n ∈ A, R ≤ n ∧ n ≤ R + H ∧ (d : ℤ) ∣ (n : ℤ) - R)
    (hgap : |3 * P.coeff 3 * R + P.coeff 2| * (4*(H:ℤ)^2) +
       |P.coeff 3| * (4*(H:ℤ)^3) <
       |3 * P.coeff 3 * (R:ℤ)^2 + 2 * P.coeff 2 * R + P.coeff 1| *
         ((d:ℤ)*(d / Int.gcd (d:ℤ) (3 * P.coeff 3 * (R:ℤ)^2 + 2 * P.coeff 2 * R + P.coeff 1) : ℕ)))
    (M : ℕ) (ε : ℝ) :
    frozenCount P A M ε = 0 := by
  classical
  unfold frozenCount
  dsimp only
  apply Finset.card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hm, heq, _, _, _, _, hpos, _⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  have hh := collision_linear_sum P hP R H d hd z.1 z.2
    (fun i => hA _ ((Fintype.mem_piFinset.mp hx) i))
    (fun i => hA _ ((Fintype.mem_piFinset.mp hy) i)) (by simpa using hgap) heq
  simp [hh] at hpos
  exact (not_lt_of_ge (by positivity : 0 ≤ (M:ℝ) ^ (ε/2))) hpos

/-- For k coprime to 3, this family has width k³ at a starting point of order k⁴. -/
theorem cube_power_family_gap (k : ℕ) (hk : 0 < k) (hc : k.Coprime 3) :
    let R : ℕ := 16*k^4+1
    let H : ℕ := k^3
    Int.gcd (k:ℤ) (3*(R:ℤ)^2) = 1 ∧
      4*(3*R*H^2+H^3) < 3*R^2*k^2 := by
  dsimp only
  constructor
  · have hR : k.Coprime (16*k^4+1) := by
      rw [show 16*k^4+1 = (16*k^3)*k+1 by ring, Nat.coprime_mul_right_add_right]
      simp
    have h := hc.mul_right (hR.pow_right 2)
    change ((k:ℤ).gcd (3*((16*k^4+1 : ℕ):ℤ)^2)) = 1
    convert h.gcd_eq_one using 1
    norm_cast
  · have h₁ : 0 < k^9 := pow_pos hk _
    have h₂ : 0 < k^2 := pow_pos hk _
    have h₃ : k^9 ≤ k^10 := Nat.pow_le_pow_right hk (by decide)
    nlinarith only [h₁,h₂,h₃]

def familyIndices (k : ℕ) : Finset ℕ :=
  range k ∪ (range k).image (fun j => k*j)

def familySupport (k : ℕ) : Finset ℕ :=
  (familyIndices k).image (fun j => (16*k^4 + 1) + k*j)

def twofoldDifference (A : Finset ℕ) : Finset ℤ :=
  let S := (A.product A).image fun p => (p.1 : ℤ) + p.2
  (S.product S).image fun p => p.1 - p.2

theorem family_card_le (k : ℕ) : (familySupport k).card ≤ 2*k := calc
  _ ≤ (familyIndices k).card := card_image_le
  _ ≤ _ := card_union_le _ _
  _ ≤ (range k).card + (range k).card := Nat.add_le_add_left card_image_le _
  _ = _ := by simp [two_mul]

theorem family_members (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : n ∈ familySupport k) :
    16*k^4+1 ≤ n ∧ n ≤ (16*k^4+1)+k^3 ∧ (k:ℤ) ∣ (n:ℤ) - (16*k^4+1:ℕ) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
  have hj' : j ≤ k^2 := by
    obtain hj | hj := mem_union.mp hj
    · exact (mem_range.mp hj).le.trans (by nlinarith [sq_nonneg (k-1:ℤ)])
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      simpa [pow_two] using Nat.mul_le_mul_left k (mem_range.mp hi).le
  refine ⟨by omega, ?_, ?_⟩
  · have := Nat.mul_le_mul_left k hj'
    nlinarith
  · refine ⟨(j:ℤ), ?_⟩
    push_cast
    ring

theorem family_large_difference (k : ℕ) (hk : 0 < k) :
    k^2 ≤ (twofoldDifference (familySupport k)).card := by
  let f (t : ℕ) := (k:ℤ)*(t:ℤ)
  have hf : Function.Injective f := by
    intro x y heq
    exact_mod_cast (mul_left_cancel₀ (by exact_mod_cast hk.ne' : (k:ℤ) ≠ 0) heq)
  have size : ((range (k^2)).image f).card = k^2 := by
    rw [card_image_of_injective _ hf, card_range]
  rw [← size]
  apply card_le_card
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  have hi := Nat.mod_lt t hk
  have hj : t/k < k := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [pow_two] using mem_range.mp ht)
  let R := 16*k^4+1
  have elem (i : ℕ) (hi : i ∈ familyIndices k) : R+k*i ∈ familySupport k := mem_image.mpr ⟨i,hi,rfl⟩
  have h0 : R ∈ familySupport k := by
    simpa using elem 0 (mem_union_left _ (mem_range.mpr hk))
  have hu := elem (t%k) (mem_union_left _ (mem_range.mpr hi))
  have hv := elem (k*(t/k)) (mem_union_right _ (mem_image.mpr ⟨_,mem_range.mpr hj,rfl⟩))
  let A := familySupport k
  let S := (A.product A).image fun p => (p.1:ℤ)+p.2
  have addmem (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) : (a:ℤ)+b ∈ S :=
    mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
  change f t ∈ (S.product S).image (fun p => p.1-p.2)
  apply mem_image.mpr
  refine ⟨((((R+k*(t%k):ℕ):ℤ) + ((R+k*(k*(t/k)):ℕ):ℤ)), ((R:ℤ)+(R:ℤ))),
    mem_product.mpr ⟨addmem _ _ hu hv,addmem _ _ h0 h0⟩, ?_⟩
  dsimp [f]
  have he : ((t%k:ℕ):ℤ)+(k:ℤ)*((t/k:ℕ):ℤ) = t := by exact_mod_cast Nat.mod_add_div t k
  push_cast at he ⊢
  linear_combination (k:ℤ) * he

/-- On this explicit large-difference family every one of the frozen filtered
counts is zero. The ambient upper bound can in particular be R + k³. -/
theorem family_frozen_count_zero (k : ℕ) (hk : 0 < k) (hc : k.Coprime 3) (M : ℕ) (ε : ℝ) :
    frozenCount ((Polynomial.X : Polynomial ℤ)^3) (familySupport k) M ε = 0 := by
  let R := 16*k^4+1
  let H := k^3
  obtain ⟨hg, hin⟩ := cube_power_family_gap k hk hc
  change Int.gcd (k:ℤ) (3*(R:ℤ)^2) = 1 at hg
  change 4*(3*R*H^2+H^3) < 3*R^2*k^2 at hin
  have hin' : (4:ℤ)*(3*(R:ℤ)*(H:ℤ)^2+(H:ℤ)^3) < 3*(R:ℤ)^2*(k:ℤ)^2 := by exact_mod_cast hin
  apply frozen_filter_card_zero _ (by simp) R H k hk _ (family_members k hk)
  norm_num [Polynomial.coeff_X_pow, hg, abs_mul, abs_pow]
  nlinarith only [hin']

end TransverseCubicProgression

#print axioms TransverseCubicProgression.collision_linear_sum
#print axioms TransverseCubicProgression.frozen_filter_card_zero
#print axioms TransverseCubicProgression.cube_power_family_gap

#print axioms TransverseCubicProgression.family_large_difference
#print axioms TransverseCubicProgression.family_card_le
#print axioms TransverseCubicProgression.family_frozen_count_zero
