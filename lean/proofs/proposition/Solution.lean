import Target
import Mathlib.Tactic

/-!
The cone around `x` with half angle below a quarter of `π`.
Two vectors of the cone that are oriented toward `x` have a positive dot product, so three lines of
the cone have a positive triple product and lie in a common octant.
One octant for the whole cone is impossible. Some coordinate `a` of `x` in the basis satisfies
`3 * a ^ 2 ≤ ‖x‖ ^ 2`, and moving `x` slightly beyond the plane where this coordinate vanishes
gives a vector of the cone with coordinates of both signs.
-/

open scoped RealInnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The signs of the vectors of an orthonormal basis can be changed. -/
theorem flip_basis (b : OrthonormalBasis (Fin 3) ℝ E3) (e : Fin 3 → ℝ) (he : ∀ i, e i * e i = 1) :
    ∃ b' : OrthonormalBasis (Fin 3) ℝ E3, ∀ i, b' i = e i • b i := by
  have ho : Orthonormal ℝ (Set.domRestrict Set.univ fun i => e i • b i) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, -⟩ ⟨j, -⟩
    change ⟪e i • b i, e j • b j⟫ = _
    simp only [real_inner_smul_left, real_inner_smul_right, b.inner_eq_ite, Subtype.mk.injEq]
    split_ifs with h
    · subst h
      rw [mul_one, he]
    · simp
  obtain ⟨b', hb'⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b', fun i => hb' i (Set.mem_univ i)⟩

/-- Axes that do not see `x` and `y` can be oriented toward `z`. -/
theorem orient_basis (b : OrthonormalBasis (Fin 3) ℝ E3) (x y z : E3)
    (h : ∀ i, (0 ≤ ⟪b i, z⟫ ∧ 0 ≤ ⟪b i, x⟫ ∧ 0 ≤ ⟪b i, y⟫) ∨ (⟪b i, x⟫ = 0 ∧ ⟪b i, y⟫ = 0)) :
    ∃ b' : OrthonormalBasis (Fin 3) ℝ E3,
      ∀ i, 0 ≤ ⟪b' i, x⟫ ∧ 0 ≤ ⟪b' i, y⟫ ∧ 0 ≤ ⟪b' i, z⟫ := by
  obtain ⟨b', hb'⟩ := flip_basis b (fun i => if 0 ≤ ⟪b i, z⟫ then 1 else -1)
    (fun i => by split_ifs <;> norm_num)
  refine ⟨b', fun i => ?_⟩
  rw [hb' i]
  simp only [real_inner_smul_left]
  split_ifs with hz
  · rcases h i with ⟨-, h1, h2⟩ | ⟨h1, h2⟩
    · simpa using ⟨h1, h2, hz⟩
    · simpa [h1, h2] using hz
  · push Not at hz
    rcases h i with ⟨h0, -, -⟩ | ⟨h1, h2⟩
    · linarith
    · simpa [h1, h2] using hz.le

/-- The case in which the first vector is opposite to the largest product. -/
theorem octant_aux {x y z : E3} (hx : x ≠ 0) (hxy : 0 ≤ ⟪x, y⟫) (hxz : 0 ≤ ⟪x, z⟫)
    (h : ⟪x, y⟫ * ⟪x, z⟫ ≤ ⟪y, z⟫ * ⟪x, x⟫) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, ∀ i, 0 ≤ ⟪b i, x⟫ ∧ 0 ≤ ⟪b i, y⟫ ∧ 0 ≤ ⟪b i, z⟫ := by
  have hN : 0 < ⟪x, x⟫ := real_inner_self_pos.2 hx
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u : E3 := ⟪x, x⟫ • y - ⟪x, y⟫ • x with hu
  have hux : ⟪u, x⟫ = 0 := by
    rw [hu, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm x y]
    ring
  have huy : 0 ≤ ⟪u, y⟫ := by
    rw [hu, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have := real_inner_mul_inner_self_le x y
    linarith
  have huz : 0 ≤ ⟪u, z⟫ := by
    rw [hu, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    linarith
  have hy : ∀ v : E3, ⟪v, x⟫ = 0 → ⟪v, u⟫ = 0 → ⟪v, y⟫ = 0 := by
    intro v h1 h2
    rw [hu, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h1, mul_zero, sub_zero]
      at h2
    exact (mul_eq_zero.1 h2).resolve_left hN.ne'
  by_cases hu0 : u = 0
  · have ho : Orthonormal ℝ (Set.domRestrict {0} (fun _ : Fin 3 => ‖x‖⁻¹ • x)) := by
      constructor
      · intro i
        change ‖‖x‖⁻¹ • x‖ = 1
        simp [norm_smul, hnx.ne']
      · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
        exact absurd (Subtype.ext (hi.trans hj.symm)) hij
    obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
    have h0 : b 0 = ‖x‖⁻¹ • x := hb 0 rfl
    apply orient_basis b x y z
    intro i
    by_cases hi : i = 0
    · subst hi
      left
      rw [h0]
      simp only [real_inner_smul_left]
      exact ⟨by positivity, by positivity, by positivity⟩
    · right
      have h1 : ⟪b i, x⟫ = 0 := by
        have := b.inner_eq_zero hi
        rw [h0, real_inner_smul_right] at this
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
      exact ⟨h1, hy _ h1 (by rw [hu0, inner_zero_right])⟩
  · have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have ho : Orthonormal ℝ (Set.domRestrict {0, 1}
        (fun i : Fin 3 => if i = 0 then ‖x‖⁻¹ • x else ‖u‖⁻¹ • u)) := by
      constructor
      · rintro ⟨i, hi⟩
        change ‖if i = 0 then ‖x‖⁻¹ • x else ‖u‖⁻¹ • u‖ = 1
        split_ifs <;> simp [norm_smul, hnx.ne', hnu.ne']
      · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ hij
        · exact absurd rfl hij
        · change ⟪‖x‖⁻¹ • x, ‖u‖⁻¹ • u⟫ = 0
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u x, hux]
          simp
        · change ⟪‖u‖⁻¹ • u, ‖x‖⁻¹ • x⟫ = 0
          rw [real_inner_smul_left, real_inner_smul_right, hux]
          simp
        · exact absurd rfl hij
    obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
    have h0 : b 0 = ‖x‖⁻¹ • x := by simpa using hb 0 (by simp)
    have h1 : b 1 = ‖u‖⁻¹ • u := by simpa using hb 1 (by simp)
    apply orient_basis b x y z
    intro i
    by_cases hi : i = 0
    · subst hi
      left
      rw [h0]
      simp only [real_inner_smul_left]
      exact ⟨by positivity, by positivity, by positivity⟩
    · by_cases hi1 : i = 1
      · subst hi1
        left
        rw [h1]
        simp only [real_inner_smul_left]
        exact ⟨by positivity, by rw [hux]; simp, by positivity⟩
      · right
        have h2 : ⟪b i, x⟫ = 0 := by
          have := b.inner_eq_zero hi
          rw [h0, real_inner_smul_right] at this
          exact (mul_eq_zero.1 this).resolve_left (by positivity)
        have h3 : ⟪b i, u⟫ = 0 := by
          have := b.inner_eq_zero hi1
          rw [h1, real_inner_smul_right] at this
          exact (mul_eq_zero.1 this).resolve_left (by positivity)
        exact ⟨h2, hy _ h2 h3⟩

/-- Three vectors with nonnegative dot products lie in a common octant. -/
theorem octant {x y z : E3} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : 0 ≤ ⟪x, y⟫)
    (hxz : 0 ≤ ⟪x, z⟫) (hyz : 0 ≤ ⟪y, z⟫) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, ∀ i, 0 ≤ ⟪b i, x⟫ ∧ 0 ≤ ⟪b i, y⟫ ∧ 0 ≤ ⟪b i, z⟫ := by
  by_cases h1 : ⟪x, y⟫ * ⟪x, z⟫ ≤ ⟪y, z⟫ * ⟪x, x⟫
  · exact octant_aux hx hxy hxz h1
  by_cases h2 : ⟪y, x⟫ * ⟪y, z⟫ ≤ ⟪x, z⟫ * ⟪y, y⟫
  · obtain ⟨b, hb⟩ := octant_aux hy (by rwa [real_inner_comm]) hyz h2
    exact ⟨b, fun i => ⟨(hb i).2.1, (hb i).1, (hb i).2.2⟩⟩
  exfalso
  push Not at h1 h2
  rw [real_inner_comm x y] at h2
  have h3 := real_inner_mul_inner_self_le x y
  have hN : 0 < ⟪x, x⟫ := real_inner_self_pos.2 hx
  have hM : 0 < ⟪y, y⟫ := real_inner_self_pos.2 hy
  have h4 := mul_lt_mul'' h1 h2 (mul_nonneg hyz hN.le) (mul_nonneg hxz hM.le)
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hyz hxz)
  nlinarith

/-- Orientation of three vectors whose triple product is nonnegative. -/
theorem signs (a b c : ℝ) (h : 0 ≤ c * b * a) :
    ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ 0 ≤ s * c ∧ 0 ≤ t * b ∧ 0 ≤ s * t * a := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · exact ⟨-1, -1, by simp, by simp, by linarith, by linarith,
        by nlinarith [nonneg_of_mul_nonneg_right h (mul_pos_of_neg_of_neg hc hb)]⟩
    · rcases le_total 0 a with ha | ha
      · exact ⟨-1, -1, by simp, by simp, by linarith, by simp [hb], by linarith⟩
      · exact ⟨-1, 1, by simp, by simp, by linarith, by simp [hb], by linarith⟩
    · have : a ≤ 0 := by
        by_contra ha
        push Not at ha
        nlinarith [mul_pos (mul_pos (neg_pos.2 hc) hb) ha]
      exact ⟨-1, 1, by simp, by simp, by linarith, by linarith, by linarith⟩
  · rcases le_total 0 b with hb | hb <;> rcases le_total 0 a with ha | ha
    · exact ⟨1, 1, by simp, by simp, by simp [hc], by linarith, by linarith⟩
    · exact ⟨-1, 1, by simp, by simp, by simp [hc], by linarith, by linarith⟩
    · exact ⟨-1, -1, by simp, by simp, by simp [hc], by linarith, by linarith⟩
    · exact ⟨1, -1, by simp, by simp, by simp [hc], by linarith, by linarith⟩
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · have : a ≤ 0 := by
        by_contra ha
        push Not at ha
        nlinarith [mul_pos (mul_pos hc (neg_pos.2 hb)) ha]
      exact ⟨1, -1, by simp, by simp, by linarith, by linarith, by linarith⟩
    · rcases le_total 0 a with ha | ha
      · exact ⟨1, 1, by simp, by simp, by linarith, by simp [hb], by linarith⟩
      · exact ⟨1, -1, by simp, by simp, by linarith, by simp [hb], by linarith⟩
    · exact ⟨1, 1, by simp, by simp, by linarith, by linarith,
        by nlinarith [nonneg_of_mul_nonneg_right h (mul_pos hc hb)]⟩

theorem one_sign {b : OrthonormalBasis (Fin 3) ℝ E3} {v : E3} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : ∀ i, 0 ≤ ⟪b i, s • v⟫) : (∀ i, 0 ≤ ⟪b i, v⟫) ∨ (∀ i, ⟪b i, v⟫ ≤ 0) := by
  rcases hs with rfl | rfl
  · left
    intro i
    simpa using h i
  · right
    intro i
    simpa using h i

/-- The product test gives a common octant for three lines. -/
theorem triple_octant {p q r : Projectivization ℝ E3}
    (h : 0 ≤ ⟪p.rep, q.rep⟫ * ⟪p.rep, r.rep⟫ * ⟪q.rep, r.rep⟫) :
    sameOctant56328 {p, q, r} := by
  obtain ⟨s, t, hs, ht, h1, h2, h3⟩ := signs _ _ _ h
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨b, hb⟩ := octant (x := p.rep) (y := s • q.rep) (z := t • r.rep) p.rep_nonzero
    (smul_ne_zero hs0 q.rep_nonzero)
    (by rwa [real_inner_smul_right]) (by rwa [real_inner_smul_right])
    (by rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]; exact h3)
  refine ⟨b, ?_⟩
  rintro l (rfl | rfl | rfl)
  · exact Or.inl fun i => (hb i).1
  · exact one_sign hs fun i => (hb i).2.1
  · exact one_sign ht fun i => (hb i).2.2

/-- Two vectors of the cone, oriented toward the axis, have a positive dot product. -/
theorem cone_pair {x p q : E3} (hx : x ≠ 0) (hp : ‖x‖ ^ 2 * ‖p‖ ^ 2 < 2 * ⟪x, p⟫ ^ 2)
    (hq : ‖x‖ ^ 2 * ‖q‖ ^ 2 < 2 * ⟪x, q⟫ ^ 2) : 0 < ⟪x, p⟫ * ⟪x, q⟫ * ⟪p, q⟫ := by
  have hN : 0 < ‖x‖ ^ 2 := by positivity
  have hcs := real_inner_mul_inner_self_le (‖x‖ ^ 2 • p - ⟪x, p⟫ • x) (‖x‖ ^ 2 • q - ⟪x, q⟫ • x)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x p, real_inner_comm x q] at hcs
  simp only [real_inner_self_eq_norm_sq] at hcs
  have h1 := real_inner_mul_inner_self_le x p
  have h2 := real_inner_mul_inner_self_le x q
  simp only [real_inner_self_eq_norm_sq] at h1 h2
  generalize ‖x‖ ^ 2 = N at *
  generalize ‖p‖ ^ 2 = P at *
  generalize ‖q‖ ^ 2 = Q at *
  generalize ⟪x, p⟫ = a at *
  generalize ⟪x, q⟫ = b at *
  generalize ⟪p, q⟫ = c at *
  have h3 : N ^ 2 * (N * c - a * b) ^ 2 ≤ N ^ 2 * ((N * P - a ^ 2) * (N * Q - b ^ 2)) := by
    nlinarith [hcs]
  have h4 : (N * c - a * b) ^ 2 ≤ (N * P - a ^ 2) * (N * Q - b ^ 2) :=
    le_of_mul_le_mul_left h3 (by positivity)
  have h5 : (N * P - a ^ 2) * (N * Q - b ^ 2) < a ^ 2 * b ^ 2 :=
    mul_lt_mul'' (by linarith) (by linarith) (by nlinarith) (by nlinarith)
  have h6 : 0 < N * (a * b * c) := by nlinarith [sq_nonneg (N * c)]
  exact (mul_pos_iff_of_pos_left hN).1 h6

theorem cone_weak {x : E3} (hx : x ≠ 0) : weakOctant56328 (coneLines56328 x) := by
  intro T hT hc
  obtain ⟨p, q, r, -, -, -, rfl⟩ := Set.ncard_eq_three.1 hc
  have hp : p ∈ coneLines56328 x := hT (by simp)
  have hq : q ∈ coneLines56328 x := hT (by simp)
  have hr : r ∈ coneLines56328 x := hT (by simp)
  apply triple_octant
  have h1 := cone_pair hx hp hq
  have h2 := cone_pair hx hp hr
  have h3 := cone_pair hx hq hr
  have h4 := mul_pos (mul_pos h1 h2) h3
  have e : ⟪x, p.rep⟫ * ⟪x, q.rep⟫ * ⟪p.rep, q.rep⟫ * (⟪x, p.rep⟫ * ⟪x, r.rep⟫ * ⟪p.rep, r.rep⟫) *
      (⟪x, q.rep⟫ * ⟪x, r.rep⟫ * ⟪q.rep, r.rep⟫) = (⟪x, p.rep⟫ * ⟪x, q.rep⟫ * ⟪x, r.rep⟫) ^ 2 *
      (⟪p.rep, q.rep⟫ * ⟪p.rep, r.rep⟫ * ⟪q.rep, r.rep⟫) := by ring
  rw [e] at h4
  exact (pos_of_mul_pos_right h4 (sq_nonneg _)).le

/-- A common octant for the cone gives one sign to the coordinates of each vector of the cone. -/
theorem cone_sign {x : E3} {b : OrthonormalBasis (Fin 3) ℝ E3}
    (h : ∀ p ∈ coneLines56328 x, (∀ i, 0 ≤ ⟪b i, p.rep⟫) ∨ (∀ i, ⟪b i, p.rep⟫ ≤ 0)) (v : E3)
    (hv : ‖x‖ ^ 2 * ‖v‖ ^ 2 < 2 * ⟪x, v⟫ ^ 2) : (∀ i, 0 ≤ ⟪b i, v⟫) ∨ (∀ i, ⟪b i, v⟫ ≤ 0) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv0
  have ha' : (Projectivization.mk ℝ v hv0).rep = (a : ℝ) • v := ha.symm
  have ha0 : (a : ℝ) ≠ 0 := a.ne_zero
  have hm : Projectivization.mk ℝ v hv0 ∈ coneLines56328 x := by
    change ‖x‖ ^ 2 * ‖(Projectivization.mk ℝ v hv0).rep‖ ^ 2 <
      2 * ⟪x, (Projectivization.mk ℝ v hv0).rep⟫ ^ 2
    rw [ha', real_inner_smul_right, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    have : 0 < (a : ℝ) ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_left hv this]
  have key := h _ hm
  rw [ha'] at key
  simp only [real_inner_smul_right] at key
  rcases lt_or_gt_of_ne ha0 with hs | hs
  · rcases key with k | k
    · exact Or.inr fun i => by nlinarith [k i]
    · exact Or.inl fun i => by nlinarith [k i]
  · rcases key with k | k
    · exact Or.inl fun i => by nlinarith [k i]
    · exact Or.inr fun i => by nlinarith [k i]

/-- No basis works when the axis has nonnegative coordinates. -/
theorem cone_aux {x : E3} (hx : x ≠ 0) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (h : ∀ v : E3, ‖x‖ ^ 2 * ‖v‖ ^ 2 < 2 * ⟪x, v⟫ ^ 2 →
      (∀ i, 0 ≤ ⟪b i, v⟫) ∨ (∀ i, ⟪b i, v⟫ ≤ 0)) (hpos : ∀ i, 0 ≤ ⟪b i, x⟫) : False := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hsum : ⟪b 0, x⟫ ^ 2 + ⟪b 1, x⟫ ^ 2 + ⟪b 2, x⟫ ^ 2 = ‖x‖ ^ 2 := by
    have := b.sum_inner_mul_inner x x
    rw [Fin.sum_univ_three, real_inner_self_eq_norm_sq, real_inner_comm (b 0) x,
      real_inner_comm (b 1) x, real_inner_comm (b 2) x] at this
    linarith
  obtain ⟨i, hi⟩ : ∃ i, 3 * ⟪b i, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    by_contra hc
    push Not at hc
    linarith [hc 0, hc 1, hc 2]
  have hbi : ⟪b i, b i⟫ = 1 := by simp
  have ha0 := hpos i
  have hv : ‖x‖ ^ 2 * ‖x - (⟪b i, x⟫ + ‖x‖ / 100) • b i‖ ^ 2 <
      2 * ⟪x, x - (⟪b i, x⟫ + ‖x‖ / 100) • b i⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x - _)]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hbi,
      real_inner_comm (b i) x]
    rw [real_inner_self_eq_norm_sq]
    generalize ⟪b i, x⟫ = a at *
    generalize ‖x‖ = r at *
    have har : a ≤ r := by nlinarith
    have h1 : a * r ≤ r ^ 2 := by nlinarith
    have h2 : 0 ≤ a * r := by positivity
    have hM : 2 * r ^ 2 ≤ 3 * (r ^ 2 - a ^ 2) := by linarith
    have h3 : 2 * r ^ 4 ≤ 9 * ((r ^ 2 - a ^ 2) * (r ^ 2 - 2 * a ^ 2)) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hi) (sq_nonneg r), mul_nonneg (sub_nonneg.2 hi)
        (sq_nonneg a), mul_nonneg (sub_nonneg.2 hi) (sub_nonneg.2 hi)]
    have h4 : (r ^ 2 - a ^ 2) * (a * r) ≤ r ^ 2 * r ^ 2 :=
      mul_le_mul (by nlinarith [sq_nonneg a]) h1 h2 (sq_nonneg r)
    have h5 : 0 < r ^ 4 := by positivity
    nlinarith [sq_nonneg (a * r)]
  have hco : ∀ j, ⟪b j, x - (⟪b i, x⟫ + ‖x‖ / 100) • b i⟫ =
      ⟪b j, x⟫ - (⟪b i, x⟫ + ‖x‖ / 100) * (if j = i then 1 else 0) := by
    intro j
    rw [inner_sub_right, real_inner_smul_right, b.inner_eq_ite]
  rcases h _ hv with k | k
  · have := k i
    rw [hco] at this
    simp only [ite_true] at this
    linarith
  · have hz : ∀ j, j ≠ i → ⟪b j, x⟫ = 0 := by
      intro j hj
      have := k j
      rw [hco] at this
      simp only [hj, ite_false, mul_zero, sub_zero] at this
      exact le_antisymm this (hpos j)
    have hall : ⟪b i, x⟫ ^ 2 = ‖x‖ ^ 2 := by
      rw [← hsum]
      fin_cases i
      · have h1 := hz 1 (by decide)
        have h2 := hz 2 (by decide)
        simp [h1, h2]
      · have h1 := hz 0 (by decide)
        have h2 := hz 2 (by decide)
        simp [h1, h2]
      · have h1 := hz 0 (by decide)
        have h2 := hz 1 (by decide)
        simp [h1, h2]
    have : 0 < ‖x‖ ^ 2 := by positivity
    linarith

theorem cone_not {x : E3} (hx : x ≠ 0) : ¬ sameOctant56328 (coneLines56328 x) := by
  rintro ⟨b, hb⟩
  have h := cone_sign hb
  have hN : 0 < ‖x‖ ^ 2 := by positivity
  rcases h x (by rw [real_inner_self_eq_norm_sq]; nlinarith [mul_pos hN hN]) with k | k
  · exact cone_aux hx b h k
  · refine cone_aux (neg_ne_zero.2 hx) b (fun v hv => h v ?_) (fun i => ?_)
    · simpa using hv
    · simpa using k i

theorem wishpool_solution : wishpool_target_prop := fun _ hx => ⟨cone_weak hx, cone_not hx⟩
