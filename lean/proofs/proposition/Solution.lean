import Target

private abbrev P2 := (Fin 2 → ℝ) × (Fin 2 → ℝ)

private def dom2 : Set P2 :=
  {p : P2 | (∀ i : Fin 2, 0 ≤ p.1 i) ∧ (∀ j : Fin 2, 0 ≤ p.2 j ∧ p.2 j ≤ 1)}

private def box4 (a0 b0 a1 b1 c0 d0 c1 d1 : ℝ) : Set P2 :=
  (Set.univ.pi (fun i : Fin 2 => if i = 0 then Set.Ico a0 b0 else Set.Ico a1 b1)) ×ˢ
  (Set.univ.pi (fun j : Fin 2 => if j = 0 then Set.Icc c0 d0 else Set.Icc c1 d1))

private lemma mem_box4_coords {a0 b0 a1 b1 c0 d0 c1 d1 : ℝ} {p : P2}
    (hp : p ∈ box4 a0 b0 a1 b1 c0 d0 c1 d1) :
    (a0 ≤ p.1 0 ∧ p.1 0 < b0) ∧ (a1 ≤ p.1 1 ∧ p.1 1 < b1) ∧
    (c0 ≤ p.2 0 ∧ p.2 0 ≤ d0) ∧ (c1 ≤ p.2 1 ∧ p.2 1 ≤ d1) := by
  have hx0 := hp.1 0 (Set.mem_univ 0)
  have hx1 := hp.1 1 (Set.mem_univ 1)
  have hy0 := hp.2 0 (Set.mem_univ 0)
  have hy1 := hp.2 1 (Set.mem_univ 1)
  simp only [ite_true, Fin.reduceEq, ite_false, Set.mem_Ico, Set.mem_Icc] at hx0 hx1 hy0 hy1
  exact ⟨hx0, hx1, hy0, hy1⟩

private lemma measurableSet_box4 (a0 b0 a1 b1 c0 d0 c1 d1 : ℝ) :
    MeasurableSet (box4 a0 b0 a1 b1 c0 d0 c1 d1) := by
  unfold box4
  refine MeasurableSet.prod (MeasurableSet.univ_pi ?_) (MeasurableSet.univ_pi ?_)
  · intro i
    fin_cases i <;> simp [measurableSet_Ico]
  · intro j
    fin_cases j <;> simp [measurableSet_Icc]

private lemma volume_box4 (a0 b0 a1 b1 c0 d0 c1 d1 : ℝ) :
    MeasureTheory.volume (box4 a0 b0 a1 b1 c0 d0 c1 d1) =
      ENNReal.ofReal (b0 - a0) * ENNReal.ofReal (b1 - a1) *
        (ENNReal.ofReal (d0 - c0) * ENNReal.ofReal (d1 - c1)) := by
  unfold box4
  change (MeasureTheory.volume.prod MeasureTheory.volume) _ = _
  rw [MeasureTheory.Measure.prod_prod]
  change (MeasureTheory.Measure.pi (fun _ : Fin 2 => MeasureTheory.volume)) _ *
    (MeasureTheory.Measure.pi (fun _ : Fin 2 => MeasureTheory.volume)) _ = _
  rw [MeasureTheory.Measure.pi_pi, MeasureTheory.Measure.pi_pi]
  simp [Fin.prod_univ_two, Real.volume_Ico, Real.volume_Icc]

private lemma measurableSet_dom2 : MeasurableSet dom2 := by
  have h : dom2 =
      (Set.univ.pi (fun _ : Fin 2 => Set.Ici (0 : ℝ))) ×ˢ
      (Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)) := by
    ext p
    simp only [dom2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ,
      Set.mem_Ici, Set.mem_Icc, true_implies]
  rw [h]
  exact MeasurableSet.prod
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ici))
    (MeasurableSet.univ_pi (fun _ => measurableSet_Icc))

private lemma exp_neg_le_one {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ 1 := by
  rw [Real.exp_neg]
  have h1 : 1 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  exact inv_le_one_of_one_le₀ h1

private lemma one_sub_le_exp_neg {u : ℝ} : 1 - u ≤ Real.exp (-u) := by
  linarith [Real.add_one_le_exp (-u)]

private lemma exp_neg_le_one_sub_add_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 := by
  have h1 : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hsq : (1 + u / 2) ^ 2 ≤ Real.exp u := by
    have hpos : 0 ≤ 1 + u / 2 := by linarith
    calc (1 + u / 2) ^ 2 ≤ Real.exp (u / 2) ^ 2 := by nlinarith
      _ = Real.exp (u / 2) * Real.exp (u / 2) := sq _
      _ = Real.exp (u / 2 + u / 2) := (Real.exp_add _ _).symm
      _ = Real.exp u := by ring_nf
  have hq : 0 ≤ 1 - u + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hprod : 1 ≤ (1 - u + u ^ 2) * Real.exp u := by
    have h2 : 1 ≤ (1 - u + u ^ 2) * (1 + u / 2) ^ 2 := by
      have : (1 - u + u ^ 2) * (1 + u / 2) ^ 2 - 1 =
          u ^ 2 / 4 + 3 * u ^ 3 / 4 + u ^ 4 / 4 := by ring
      have h3 : 0 ≤ u ^ 2 / 4 + 3 * u ^ 3 / 4 + u ^ 4 / 4 := by positivity
      linarith
    have h3 : (1 - u + u ^ 2) * (1 + u / 2) ^ 2 ≤ (1 - u + u ^ 2) * Real.exp u :=
      mul_le_mul_of_nonneg_left hsq hq
    linarith
  rw [Real.exp_neg]
  have hexp : 0 < Real.exp u := Real.exp_pos u
  exact (inv_le_iff_one_le_mul₀ hexp).mpr (by linarith)

private lemma pow_six_le_exp {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ 6 ≤ 6 ^ 6 * Real.exp u := by
  have h1 : 1 + u / 6 ≤ Real.exp (u / 6) := by linarith [Real.add_one_le_exp (u / 6)]
  have hpos : 0 ≤ 1 + u / 6 := by linarith
  have h6 : (1 + u / 6) ^ 6 ≤ Real.exp (u / 6) ^ 6 := pow_le_pow_left₀ hpos h1 6
  have hexp : Real.exp (u / 6) ^ 6 = Real.exp u := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at h6
  have hle : (1 + u) ^ 6 ≤ (6 + u) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
  have hmul : 6 ^ 6 * (1 + u / 6) ^ 6 = (6 + u) ^ 6 := by
    rw [← mul_pow]
    congr 1
    ring
  linarith [mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 6 ^ 6)]

private lemma exp_neg_nat_le_half_pow (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith
  have hpow : Real.exp (-(k : ℝ)) = Real.exp (-1) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpow]
  exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hinv k

private noncomputable def baseFn (p : P2) : ℝ := by
  classical
  exact if p ∈ dom2 then Real.exp (-(p.1 0 + p.1 1)) else 0

private lemma baseFn_nonneg (p : P2) : 0 ≤ baseFn p := by
  unfold baseFn
  split_ifs
  · exact le_of_lt (Real.exp_pos _)
  · exact le_refl 0

private lemma integrable_baseFn : MeasureTheory.Integrable baseFn MeasureTheory.volume := by
  refine ⟨?_, ?_⟩
  · have hm : Measurable baseFn := by
      unfold baseFn
      refine Measurable.ite measurableSet_dom2 ?_ measurable_const
      exact Real.continuous_exp.measurable.comp
        (((continuous_apply (0 : Fin 2)).comp continuous_fst).add
          ((continuous_apply (1 : Fin 2)).comp continuous_fst) |>.neg.measurable)
    exact hm.aestronglyMeasurable
  · unfold MeasureTheory.HasFiniteIntegral
    let ubox : ℕ × ℕ → Set P2 := fun ij =>
      box4 (ij.1 : ℝ) ((ij.1 : ℝ) + 1) (ij.2 : ℝ) ((ij.2 : ℝ) + 1) 0 1 0 1
    let g : ℕ × ℕ → P2 → ENNReal := fun ij =>
      (ubox ij).indicator (fun _ => ((2 : ENNReal)⁻¹) ^ (ij.1 + ij.2))
    have hle : ∀ p : P2, ‖baseFn p‖ₑ ≤ ∑' ij : ℕ × ℕ, g ij p := by
      intro p
      by_cases hp : p ∈ dom2
      · have hx0 : 0 ≤ p.1 0 := hp.1 0
        have hx1 : 0 ≤ p.1 1 := hp.1 1
        let i : ℕ := Nat.floor (p.1 0)
        let j : ℕ := Nat.floor (p.1 1)
        have hmem : p ∈ ubox (i, j) := by
          refine ⟨?_, ?_⟩
          · intro idx _
            fin_cases idx
            · exact ⟨Nat.floor_le hx0, Nat.lt_floor_add_one (p.1 0)⟩
            · exact ⟨Nat.floor_le hx1, Nat.lt_floor_add_one (p.1 1)⟩
          · intro idx _
            fin_cases idx
            · exact hp.2 0
            · exact hp.2 1
        have hterm : ‖baseFn p‖ₑ ≤ g (i, j) p := by
          simp only [g, Set.indicator_of_mem hmem, baseFn, hp, ite_true]
          rw [Real.enorm_eq_ofReal (le_of_lt (Real.exp_pos _))]
          have hexp1 : Real.exp (-(p.1 0 + p.1 1)) ≤ Real.exp (-((i + j : ℕ) : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hi : (i : ℝ) ≤ p.1 0 := Nat.floor_le hx0
            have hj : (j : ℝ) ≤ p.1 1 := Nat.floor_le hx1
            push_cast
            linarith
          have hexp2 : Real.exp (-((i + j : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ (i + j) :=
            exp_neg_nat_le_half_pow (i + j)
          calc ENNReal.ofReal (Real.exp (-(p.1 0 + p.1 1)))
              ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + j)) :=
                ENNReal.ofReal_le_ofReal (le_trans hexp1 hexp2)
            _ = (ENNReal.ofReal (1 / 2 : ℝ)) ^ (i + j) :=
                ENNReal.ofReal_pow (by norm_num) (i + j)
            _ = ((2 : ENNReal)⁻¹) ^ (i + j) := by
                congr 1
                rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
                norm_num
        exact le_trans hterm (ENNReal.le_tsum (f := fun ij => g ij p) (i, j))
      · simp [baseFn, hp]
    have hm_g : ∀ ij : ℕ × ℕ, AEMeasurable (g ij) MeasureTheory.volume := by
      intro ij
      exact (measurable_const.indicator (measurableSet_box4 _ _ _ _ _ _ _ _)).aemeasurable
    have hint : ∫⁻ p : P2, ‖baseFn p‖ₑ ∂MeasureTheory.volume ≤
        ∑' ij : ℕ × ℕ, ((2 : ENNReal)⁻¹) ^ (ij.1 + ij.2) := by
      calc ∫⁻ p : P2, ‖baseFn p‖ₑ ∂MeasureTheory.volume
          ≤ ∫⁻ p : P2, ∑' ij : ℕ × ℕ, g ij p ∂MeasureTheory.volume :=
            MeasureTheory.lintegral_mono hle
        _ = ∑' ij : ℕ × ℕ, ∫⁻ p : P2, g ij p ∂MeasureTheory.volume :=
            MeasureTheory.lintegral_tsum hm_g
        _ = ∑' ij : ℕ × ℕ, ((2 : ENNReal)⁻¹) ^ (ij.1 + ij.2) := by
            congr 1
            ext ij
            rw [MeasureTheory.lintegral_indicator_const (measurableSet_box4 _ _ _ _ _ _ _ _)]
            rw [volume_box4]
            simp
    have hsum : (∑' ij : ℕ × ℕ, ((2 : ENNReal)⁻¹) ^ (ij.1 + ij.2)) < ⊤ := by
      have hprod : (∑' ij : ℕ × ℕ, ((2 : ENNReal)⁻¹) ^ (ij.1 + ij.2)) =
          (∑' i : ℕ, ((2 : ENNReal)⁻¹) ^ i) * (∑' j : ℕ, ((2 : ENNReal)⁻¹) ^ j) := by
        rw [ENNReal.tsum_prod (f := fun i j => ((2 : ENNReal)⁻¹) ^ (i + j))]
        simp_rw [pow_add, ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right]
      rw [hprod, ENNReal.tsum_geometric]
      have hlt : (1 - (2 : ENNReal)⁻¹)⁻¹ < ⊤ := by
        rw [ENNReal.inv_lt_top]
        exact tsub_pos_of_lt (by norm_num)
      exact ENNReal.mul_lt_top hlt hlt
    exact lt_of_le_of_lt hint hsum

private def polyP (u y0 y1 s : ℝ) : ℝ :=
  (u + s * (1 - y0)) * (u + s * (1 - y1))

private lemma polyP_nonneg {u y0 y1 s : ℝ} (hu : 0 ≤ u) (hy0 : y0 ≤ 1) (hy1 : y1 ≤ 1)
    (hs : 0 ≤ s) : 0 ≤ polyP u y0 y1 s := by
  unfold polyP
  exact mul_nonneg (by nlinarith) (by nlinarith)

private lemma polyP_pos {u y0 y1 s : ℝ} (hu : 0 < u) (hy0 : y0 ≤ 1) (hy1 : y1 ≤ 1)
    (hs : 0 ≤ s) : 0 < polyP u y0 y1 s := by
  unfold polyP
  exact mul_pos (by nlinarith) (by nlinarith)

private lemma polyP_le_sq {u y0 y1 s : ℝ} (hu : 0 ≤ u) (hy0 : 0 ≤ y0) (hy0' : y0 ≤ 1)
    (hy1 : 0 ≤ y1) (hy1' : y1 ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    polyP u y0 y1 s ≤ (1 + u) ^ 2 := by
  unfold polyP
  have ha : u + s * (1 - y0) ≤ 1 + u := by nlinarith
  have hb : u + s * (1 - y1) ≤ 1 + u := by nlinarith
  have ha0 : 0 ≤ u + s * (1 - y0) := by nlinarith
  have hb0 : 0 ≤ u + s * (1 - y1) := by nlinarith
  calc (u + s * (1 - y0)) * (u + s * (1 - y1))
      ≤ (1 + u) * (1 + u) := mul_le_mul ha hb hb0 (by linarith)
    _ = (1 + u) ^ 2 := (sq _).symm

private noncomputable def w0 (p : P2) : ℝ :=
  Real.exp (-2 * (p.1 0 + p.1 1)) * (p.1 0 - p.1 1) ^ 2 * (p.2 0 - p.2 1) ^ 2

private lemma w0_nonneg (p : P2) : 0 ≤ w0 p := by
  unfold w0
  positivity

private lemma w0_mul_pow_le_baseFn {p : P2} (hp : p ∈ dom2) :
    w0 p * (1 + p.1 0) ^ 2 * (1 + p.1 1) ^ 2 ≤ 6 ^ 6 * baseFn p := by
  have hx0 : 0 ≤ p.1 0 := hp.1 0
  have hx1 : 0 ≤ p.1 1 := hp.1 1
  have hy0 : 0 ≤ p.2 0 ∧ p.2 0 ≤ 1 := hp.2 0
  have hy1 : 0 ≤ p.2 1 ∧ p.2 1 ≤ 1 := hp.2 1
  have hysq : (p.2 0 - p.2 1) ^ 2 ≤ 1 := by nlinarith
  have hxsq : (p.1 0 - p.1 1) ^ 2 ≤ (1 + (p.1 0 + p.1 1)) ^ 2 := by nlinarith
  have h10 : (1 + p.1 0) ^ 2 ≤ (1 + (p.1 0 + p.1 1)) ^ 2 := by nlinarith
  have h11 : (1 + p.1 1) ^ 2 ≤ (1 + (p.1 0 + p.1 1)) ^ 2 := by nlinarith
  have hpow6 : (p.1 0 - p.1 1) ^ 2 * (p.2 0 - p.2 1) ^ 2 * (1 + p.1 0) ^ 2 * (1 + p.1 1) ^ 2 ≤
      (1 + (p.1 0 + p.1 1)) ^ 6 := by
    have ha : (p.1 0 - p.1 1) ^ 2 * (p.2 0 - p.2 1) ^ 2 ≤ (1 + (p.1 0 + p.1 1)) ^ 2 := by
      nlinarith [sq_nonneg (p.1 0 - p.1 1), sq_nonneg (p.2 0 - p.2 1)]
    have hb : (1 + p.1 0) ^ 2 * (1 + p.1 1) ^ 2 ≤ (1 + (p.1 0 + p.1 1)) ^ 4 := by
      nlinarith [sq_nonneg (1 + p.1 0), sq_nonneg (1 + p.1 1)]
    calc (p.1 0 - p.1 1) ^ 2 * (p.2 0 - p.2 1) ^ 2 * (1 + p.1 0) ^ 2 * (1 + p.1 1) ^ 2
        = ((p.1 0 - p.1 1) ^ 2 * (p.2 0 - p.2 1) ^ 2) * ((1 + p.1 0) ^ 2 * (1 + p.1 1) ^ 2) := by ring
      _ ≤ (1 + (p.1 0 + p.1 1)) ^ 2 * (1 + (p.1 0 + p.1 1)) ^ 4 :=
          mul_le_mul ha hb (by positivity) (by positivity)
      _ = (1 + (p.1 0 + p.1 1)) ^ 6 := by ring
  have hexp6 : (1 + (p.1 0 + p.1 1)) ^ 6 ≤ 6 ^ 6 * Real.exp (p.1 0 + p.1 1) :=
    pow_six_le_exp (by linarith)
  have hexp_split : Real.exp (-2 * (p.1 0 + p.1 1)) * Real.exp (p.1 0 + p.1 1) =
      Real.exp (-(p.1 0 + p.1 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [w0, baseFn, hp, ite_true]
  calc Real.exp (-2 * (p.1 0 + p.1 1)) * (p.1 0 - p.1 1) ^ 2 * (p.2 0 - p.2 1) ^ 2 *
        (1 + p.1 0) ^ 2 * (1 + p.1 1) ^ 2
      = Real.exp (-2 * (p.1 0 + p.1 1)) *
          ((p.1 0 - p.1 1) ^ 2 * (p.2 0 - p.2 1) ^ 2 * (1 + p.1 0) ^ 2 * (1 + p.1 1) ^ 2) := by ring
    _ ≤ Real.exp (-2 * (p.1 0 + p.1 1)) * (6 ^ 6 * Real.exp (p.1 0 + p.1 1)) :=
        mul_le_mul_of_nonneg_left (le_trans hpow6 hexp6) (le_of_lt (Real.exp_pos _))
    _ = 6 ^ 6 * (Real.exp (-2 * (p.1 0 + p.1 1)) * Real.exp (p.1 0 + p.1 1)) := by ring
    _ = 6 ^ 6 * Real.exp (-(p.1 0 + p.1 1)) := by rw [hexp_split]

private lemma weight_two_eq (s : ℝ) (p : P2) :
    NovaesWeakCumulants.weight 2 s p =
      by
        classical
        exact if p ∈ dom2 then
          w0 p * Real.exp (-2 * s * (p.2 0 + p.2 1)) *
            polyP (p.1 0) (p.2 0) (p.2 1) s * polyP (p.1 1) (p.2 0) (p.2 1) s
        else 0 := by
  classical
  unfold NovaesWeakCumulants.weight NovaesWeakCumulants.vandermondeSq w0 polyP
  by_cases hp : p ∈ dom2
  · have hp' : (∀ i : Fin 2, 0 ≤ p.1 i) ∧ (∀ j : Fin 2, 0 ≤ p.2 j ∧ p.2 j ≤ 1) := hp
    rw [ite_eq_left_iff.mpr (fun h => absurd hp' h), ite_eq_left_iff.mpr (fun h => absurd hp h)]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Nat.cast_ofNat]
    have h01 : (0 : Fin 2) < 1 := by decide
    have h10 : ¬ ((1 : Fin 2) < 0) := by decide
    have h00 : ¬ ((0 : Fin 2) < 0) := by decide
    have h11 : ¬ ((1 : Fin 2) < 1) := by decide
    simp only [h01, h10, h00, h11, ↓reduceIte, mul_one, one_mul]
    have hexp : Real.exp (-(2 : ℝ) * (p.1 0 + p.1 1 + s * (p.2 0 + p.2 1))) =
        Real.exp (-2 * (p.1 0 + p.1 1)) * Real.exp (-2 * s * (p.2 0 + p.2 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  · have hp' : ¬ ((∀ i : Fin 2, 0 ≤ p.1 i) ∧ (∀ j : Fin 2, 0 ≤ p.2 j ∧ p.2 j ≤ 1)) := hp
    rw [ite_eq_right_iff.mpr (fun h => absurd h hp'), ite_eq_right_iff.mpr (fun h => absurd h hp)]

private lemma delay_two_eq (s : ℝ) (x : Fin 2 → ℝ) :
    NovaesWeakCumulants.delay 2 s x = (1 / 2 : ℝ) * ((s + x 0)⁻¹ + (s + x 1)⁻¹) := by
  unfold NovaesWeakCumulants.delay
  simp [Fin.sum_univ_two, one_div]

private lemma weight_two_nonneg {s : ℝ} (hs : 0 ≤ s) (p : P2) :
    0 ≤ NovaesWeakCumulants.weight 2 s p := by
  rw [weight_two_eq]
  split_ifs with hp
  · have hp0 := polyP_nonneg (hp.1 0) (hp.2 0).2 (hp.2 1).2 hs
    have hp1 := polyP_nonneg (hp.1 1) (hp.2 0).2 (hp.2 1).2 hs
    have hw : 0 ≤ w0 p := w0_nonneg p
    have he : 0 ≤ Real.exp (-2 * s * (p.2 0 + p.2 1)) := le_of_lt (Real.exp_pos _)
    positivity
  · exact le_refl 0

private lemma measurable_weight_two (s : ℝ) :
    Measurable (NovaesWeakCumulants.weight 2 s) := by
  have heq : NovaesWeakCumulants.weight 2 s = fun p : P2 => by
      classical
      exact if p ∈ dom2 then
        w0 p * Real.exp (-2 * s * (p.2 0 + p.2 1)) *
          polyP (p.1 0) (p.2 0) (p.2 1) s * polyP (p.1 1) (p.2 0) (p.2 1) s
      else 0 := by
    ext p
    exact weight_two_eq s p
  rw [heq]
  refine Measurable.ite measurableSet_dom2 ?_ measurable_const
  unfold w0 polyP
  fun_prop

private lemma measurable_delay_two (s : ℝ) :
    Measurable (fun p : P2 => NovaesWeakCumulants.delay 2 s p.1) := by
  have heq : (fun p : P2 => NovaesWeakCumulants.delay 2 s p.1) =
      fun p : P2 => (1 / 2 : ℝ) * ((s + p.1 0)⁻¹ + (s + p.1 1)⁻¹) := by
    ext p
    exact delay_two_eq s p.1
  rw [heq]
  fun_prop

private lemma weight_two_le_baseFn {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : P2) :
    NovaesWeakCumulants.weight 2 s p ≤ 6 ^ 6 * baseFn p := by
  rw [weight_two_eq]
  split_ifs with hp
  · have hy0 := hp.2 0
    have hy1 := hp.2 1
    have he : Real.exp (-2 * s * (p.2 0 + p.2 1)) ≤ 1 := by
      have harg : -2 * s * (p.2 0 + p.2 1) = -(2 * s * (p.2 0 + p.2 1)) := by ring
      rw [harg]
      exact exp_neg_le_one (by nlinarith)
    have hp0 := polyP_le_sq (hp.1 0) hy0.1 hy0.2 hy1.1 hy1.2 hs0 hs1
    have hp1 := polyP_le_sq (hp.1 1) hy0.1 hy0.2 hy1.1 hy1.2 hs0 hs1
    have hp0_nn := polyP_nonneg (hp.1 0) hy0.2 hy1.2 hs0
    have hp1_nn := polyP_nonneg (hp.1 1) hy0.2 hy1.2 hs0
    have hw : 0 ≤ w0 p := w0_nonneg p
    have he_nn : 0 ≤ Real.exp (-2 * s * (p.2 0 + p.2 1)) := le_of_lt (Real.exp_pos _)
    have h1 : w0 p * Real.exp (-2 * s * (p.2 0 + p.2 1)) ≤ w0 p :=
      mul_le_of_le_one_right hw he
    have h2 : w0 p * Real.exp (-2 * s * (p.2 0 + p.2 1)) * polyP (p.1 0) (p.2 0) (p.2 1) s ≤
        w0 p * (1 + p.1 0) ^ 2 :=
      mul_le_mul h1 hp0 hp0_nn hw
    have h3 : w0 p * Real.exp (-2 * s * (p.2 0 + p.2 1)) *
        polyP (p.1 0) (p.2 0) (p.2 1) s * polyP (p.1 1) (p.2 0) (p.2 1) s ≤
        w0 p * (1 + p.1 0) ^ 2 * (1 + p.1 1) ^ 2 :=
      mul_le_mul h2 hp1 hp1_nn (by positivity)
    exact le_trans h3 (w0_mul_pow_le_baseFn hp)
  · have hnn : 0 ≤ baseFn p := baseFn_nonneg p
    nlinarith

private lemma integrable_weight_two {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    MeasureTheory.Integrable (NovaesWeakCumulants.weight 2 s) MeasureTheory.volume := by
  refine (integrable_baseFn.const_mul (6 ^ 6 : ℝ)).mono'
    (measurable_weight_two s).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (weight_two_nonneg hs0 p)]
  exact weight_two_le_baseFn hs0 hs1 p

private lemma integrable_weight_delay_two {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    MeasureTheory.Integrable
      (fun p : P2 => NovaesWeakCumulants.weight 2 s p * NovaesWeakCumulants.delay 2 s p.1)
      MeasureTheory.volume := by
  refine (integrable_baseFn.const_mul (s⁻¹ * 6 ^ 6 : ℝ)).mono'
    ((measurable_weight_two s).mul (measurable_delay_two s)).aestronglyMeasurable ?_
  filter_upwards with p
  have hw_nn : 0 ≤ NovaesWeakCumulants.weight 2 s p := weight_two_nonneg (le_of_lt hs0) p
  by_cases hp : p ∈ dom2
  · have hx0 : 0 ≤ p.1 0 := hp.1 0
    have hx1 : 0 ≤ p.1 1 := hp.1 1
    have hd_nn : 0 ≤ NovaesWeakCumulants.delay 2 s p.1 := by
      rw [delay_two_eq]; positivity
    have hd_le : NovaesWeakCumulants.delay 2 s p.1 ≤ s⁻¹ := by
      rw [delay_two_eq]
      have h0 : (s + p.1 0)⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 (by linarith)
      have h1 : (s + p.1 1)⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 (by linarith)
      linarith
    have hbn : 0 ≤ baseFn p := baseFn_nonneg p
    rw [Real.norm_of_nonneg (mul_nonneg hw_nn hd_nn)]
    calc NovaesWeakCumulants.weight 2 s p * NovaesWeakCumulants.delay 2 s p.1
        ≤ (6 ^ 6 * baseFn p) * s⁻¹ :=
          mul_le_mul (weight_two_le_baseFn (le_of_lt hs0) hs1 p) hd_le hd_nn (by positivity)
      _ = s⁻¹ * 6 ^ 6 * baseFn p := by ring
  · have hw0 : NovaesWeakCumulants.weight 2 s p = 0 := by
      rw [weight_two_eq]; simp [hp]
    rw [hw0, zero_mul, norm_zero]
    have hnn : 0 ≤ baseFn p := baseFn_nonneg p
    positivity

private lemma integral_weight_two_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < ∫ p : P2, NovaesWeakCumulants.weight 2 s p ∂MeasureTheory.volume := by
  have hint := integrable_weight_two hs0 hs1
  have hnn : 0 ≤ NovaesWeakCumulants.weight 2 s := fun p => weight_two_nonneg hs0 p
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnn hint]
  let B : Set P2 := box4 1 2 3 4 (0 : ℝ) (1 / 4) (3 / 4) 1
  have hsub : B ⊆ Function.support (NovaesWeakCumulants.weight 2 s) := by
    intro p hpB
    rcases mem_box4_coords hpB with ⟨hx0, hx1, hy0, hy1⟩
    have hdom : p ∈ dom2 := by
      refine ⟨?_, ?_⟩
      · intro i; fin_cases i
        · change 0 ≤ p.1 0; linarith
        · change 0 ≤ p.1 1; linarith
      · intro j; fin_cases j
        · change 0 ≤ p.2 0 ∧ p.2 0 ≤ 1; constructor <;> linarith
        · change 0 ≤ p.2 1 ∧ p.2 1 ≤ 1; constructor <;> linarith
    rw [Function.mem_support, weight_two_eq]
    simp only [hdom, ite_true]
    have hpos_w0 : 0 < w0 p := by
      unfold w0
      have : 0 < (p.1 0 - p.1 1) ^ 2 := by nlinarith
      have : 0 < (p.2 0 - p.2 1) ^ 2 := by nlinarith
      have : 0 < Real.exp (-2 * (p.1 0 + p.1 1)) := Real.exp_pos _
      positivity
    have hpos_e : 0 < Real.exp (-2 * s * (p.2 0 + p.2 1)) := Real.exp_pos _
    have hpos_p0 := polyP_pos (by linarith : 0 < p.1 0) (by linarith : p.2 0 ≤ 1) (by linarith : p.2 1 ≤ 1) hs0
    have hpos_p1 := polyP_pos (by linarith : 0 < p.1 1) (by linarith : p.2 0 ≤ 1) (by linarith : p.2 1 ≤ 1) hs0
    exact ne_of_gt (by positivity)
  have hvol : 0 < MeasureTheory.volume B := by
    rw [volume_box4]
    norm_num
  exact lt_of_lt_of_le hvol (MeasureTheory.measure_mono hsub)

private lemma polyP_div_eq {u y0 y1 s : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    polyP u y0 y1 s * (s + u)⁻¹ = u + s * (1 - y0 - y1) + s ^ 2 * y0 * y1 * (s + u)⁻¹ := by
  have hne : s + u ≠ 0 := by linarith
  unfold polyP
  field_simp [hne]
  ring

private lemma three_point_inv {u t : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    2 * (t + u)⁻¹ - 12 * (2 * t + u)⁻¹ + 16 * (4 * t + u)⁻¹ =
      6 * u ^ 2 / ((t + u) * (2 * t + u) * (4 * t + u)) := by
  have h1 : t + u ≠ 0 := by linarith
  have h2 : 2 * t + u ≠ 0 := by linarith
  have h4 : 4 * t + u ≠ 0 := by linarith
  field_simp [h1, h2, h4]
  ring

private lemma exp_poly_cancel {w a0 a1 a2 a3 a4 a5 t : ℝ}
    (hw0 : 0 ≤ w) (hw2 : w ≤ 2) (ht0 : 0 < t) (ht4 : 4 * t ≤ 1) :
    let F : ℝ → ℝ := fun s =>
      Real.exp (-2 * s * w) * (a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4 + a5 * s ^ 5)
    |2 * F t - 3 * F (2 * t) + F (4 * t)| ≤
      600 * t ^ 2 * (|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) := by
  intro F
  let M := |a0| + |a1| + |a2| + |a3| + |a4| + |a5|
  have hM : 0 ≤ M := by positivity
  have hstep : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      |F s - (a0 + (a1 - 2 * w * a0) * s)| ≤ 20 * s ^ 2 * M := by
    intro s hs0 hs1
    let u := 2 * s * w
    have hu0 : 0 ≤ u := by positivity
    have hu_le : u ≤ 4 * s := by nlinarith
    have he_lo : 1 - u ≤ Real.exp (-u) := one_sub_le_exp_neg
    have he_hi : Real.exp (-u) ≤ 1 - u + u ^ 2 := exp_neg_le_one_sub_add_sq hu0
    have he_le1 : Real.exp (-u) ≤ 1 := exp_neg_le_one hu0
    have he_nn : 0 ≤ Real.exp (-u) := le_of_lt (Real.exp_pos _)
    have hr_abs : |Real.exp (-u) - (1 - u)| ≤ 16 * s ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith
    have he_m1 : |Real.exp (-u) - 1| ≤ 4 * s := by
      rw [abs_le]
      constructor <;> nlinarith
    have hEq : F s - (a0 + (a1 - 2 * w * a0) * s) =
        (Real.exp (-u) - (1 - u)) * a0 + (Real.exp (-u) - 1) * a1 * s +
        Real.exp (-u) * (a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4 + a5 * s ^ 5) := by
      have harg : -2 * s * w = -u := by ring
      simp only [F, harg, u]
      ring
    rw [hEq]
    have ht1 : |(Real.exp (-u) - (1 - u)) * a0| ≤ 16 * s ^ 2 * |a0| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hr_abs (abs_nonneg _)
    have ht2 : |(Real.exp (-u) - 1) * a1 * s| ≤ 4 * s ^ 2 * |a1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs0]
      have := mul_le_mul_of_nonneg_right he_m1 (mul_nonneg (abs_nonneg a1) hs0)
      nlinarith [abs_nonneg a1]
    have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith
    have hs4 : s ^ 4 ≤ s ^ 2 := by nlinarith
    have hs5 : s ^ 5 ≤ s ^ 2 := by nlinarith
    have ht3 : |Real.exp (-u) * (a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4 + a5 * s ^ 5)| ≤
        s ^ 2 * (|a2| + |a3| + |a4| + |a5|) := by
      rw [abs_mul, abs_of_nonneg he_nn]
      have hsum : |a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4 + a5 * s ^ 5| ≤
          s ^ 2 * (|a2| + |a3| + |a4| + |a5|) := by
        have htri := abs_add_le (a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4) (a5 * s ^ 5)
        have htri2 := abs_add_le (a2 * s ^ 2 + a3 * s ^ 3) (a4 * s ^ 4)
        have htri3 := abs_add_le (a2 * s ^ 2) (a3 * s ^ 3)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 2)] at htri3
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 3)] at htri3
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 4)] at htri2
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 5)] at htri
        nlinarith [abs_nonneg a2, abs_nonneg a3, abs_nonneg a4, abs_nonneg a5]
      have := mul_le_mul_of_nonneg_left hsum he_nn
      nlinarith [abs_nonneg (a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4 + a5 * s ^ 5)]
    have htriA := abs_add_le
      ((Real.exp (-u) - (1 - u)) * a0 + (Real.exp (-u) - 1) * a1 * s)
      (Real.exp (-u) * (a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4 + a5 * s ^ 5))
    have htriB := abs_add_le
      ((Real.exp (-u) - (1 - u)) * a0)
      ((Real.exp (-u) - 1) * a1 * s)
    nlinarith [abs_nonneg a0, abs_nonneg a1, abs_nonneg a2, abs_nonneg a3, abs_nonneg a4, abs_nonneg a5]
  have h1 := hstep t (le_of_lt ht0) (by linarith)
  have h2 := hstep (2 * t) (by linarith) (by linarith)
  have h4 := hstep (4 * t) (by linarith) (by linarith)
  have hcomb : 2 * F t - 3 * F (2 * t) + F (4 * t) =
      2 * (F t - (a0 + (a1 - 2 * w * a0) * t)) -
      3 * (F (2 * t) - (a0 + (a1 - 2 * w * a0) * (2 * t))) +
      (F (4 * t) - (a0 + (a1 - 2 * w * a0) * (4 * t))) := by ring
  rw [hcomb]
  have hA := abs_add_le
    (2 * (F t - (a0 + (a1 - 2 * w * a0) * t)) -
      3 * (F (2 * t) - (a0 + (a1 - 2 * w * a0) * (2 * t))))
    (F (4 * t) - (a0 + (a1 - 2 * w * a0) * (4 * t)))
  have hB := abs_sub
    (2 * (F t - (a0 + (a1 - 2 * w * a0) * t)))
    (3 * (F (2 * t) - (a0 + (a1 - 2 * w * a0) * (2 * t))))
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hB
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at hB
  nlinarith

private noncomputable def singH (t : ℝ) (p : P2) : ℝ := by
  classical
  exact if p ∈ dom2 then
    (1 / 2 : ℝ) * w0 p * p.2 0 * p.2 1 * (p.1 1) ^ 2 *
      (6 * (p.1 0) ^ 2 / ((t + p.1 0) * (2 * t + p.1 0) * (4 * t + p.1 0)))
  else 0

private lemma singH_nonneg {t : ℝ} (ht : 0 < t) (p : P2) : 0 ≤ singH t p := by
  unfold singH
  split_ifs with hp
  · have hx0 : 0 ≤ p.1 0 := hp.1 0
    have hy0 : 0 ≤ p.2 0 := (hp.2 0).1
    have hy1 : 0 ≤ p.2 1 := (hp.2 1).1
    have hw : 0 ≤ w0 p := w0_nonneg p
    positivity
  · exact le_refl 0

private lemma integrable_singH {t : ℝ} (ht : 0 < t) :
    MeasureTheory.Integrable (singH t) MeasureTheory.volume := by
  have hm : Measurable (singH t) := by
    unfold singH
    refine Measurable.ite measurableSet_dom2 ?_ measurable_const
    unfold w0
    fun_prop
  refine (integrable_baseFn.const_mul (3 * t⁻¹ * 6 ^ 6 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (singH_nonneg ht p)]
  unfold singH
  split_ifs with hp
  · have hx0 : 0 ≤ p.1 0 := hp.1 0
    have hx1 : 0 ≤ p.1 1 := hp.1 1
    have hy0 : 0 ≤ p.2 0 ∧ p.2 0 ≤ 1 := hp.2 0
    have hy1 : 0 ≤ p.2 1 ∧ p.2 1 ≤ 1 := hp.2 1
    have hfrac : 6 * (p.1 0) ^ 2 / ((t + p.1 0) * (2 * t + p.1 0) * (4 * t + p.1 0)) ≤
        6 * t⁻¹ := by
      have hden : t * (p.1 0) ^ 2 ≤ (t + p.1 0) * (2 * t + p.1 0) * (4 * t + p.1 0) := by
        have h1 : t ≤ t + p.1 0 := by linarith
        have h2 : p.1 0 ≤ 2 * t + p.1 0 := by linarith
        have h3 : p.1 0 ≤ 4 * t + p.1 0 := by linarith
        have h23 : (p.1 0) ^ 2 ≤ (2 * t + p.1 0) * (4 * t + p.1 0) := by nlinarith
        nlinarith [sq_nonneg (p.1 0)]
      have hpos : 0 < (t + p.1 0) * (2 * t + p.1 0) * (4 * t + p.1 0) := by positivity
      rw [div_le_iff₀ hpos]
      have hmul : 6 * t⁻¹ * (t * (p.1 0) ^ 2) = 6 * (p.1 0) ^ 2 := by field_simp
      have hle := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 6 * t⁻¹)
      linarith
    have hle1 : (1 / 2 : ℝ) * w0 p * p.2 0 * p.2 1 * (p.1 1) ^ 2 *
        (6 * (p.1 0) ^ 2 / ((t + p.1 0) * (2 * t + p.1 0) * (4 * t + p.1 0))) ≤
        3 * t⁻¹ * (w0 p * (1 + p.1 0) ^ 2 * (1 + p.1 1) ^ 2) := by
      have hw : 0 ≤ w0 p := w0_nonneg p
      have hy01 : p.2 0 * p.2 1 ≤ 1 := by nlinarith
      have h10 : 1 ≤ (1 + p.1 0) ^ 2 := by nlinarith
      have h11 : (p.1 1) ^ 2 ≤ (1 + p.1 1) ^ 2 := by nlinarith
      have hprod : (1 / 2 : ℝ) * w0 p * p.2 0 * p.2 1 * (p.1 1) ^ 2 ≤
          (1 / 2 : ℝ) * (w0 p * (1 + p.1 0) ^ 2 * (1 + p.1 1) ^ 2) := by
        have hpy : p.2 0 * p.2 1 * (p.1 1) ^ 2 ≤ (1 + p.1 0) ^ 2 * (1 + p.1 1) ^ 2 := by
          have ha : p.2 0 * p.2 1 ≤ (1 + p.1 0) ^ 2 := le_trans hy01 h10
          exact mul_le_mul ha h11 (sq_nonneg _) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hpy (by positivity : 0 ≤ (1 / 2 : ℝ) * w0 p)
        linarith
      have hnn_lhs : 0 ≤ (1 / 2 : ℝ) * w0 p * p.2 0 * p.2 1 * (p.1 1) ^ 2 := by
        have hw := w0_nonneg p
        have hy00 := (hp.2 0).1
        have hy10 := (hp.2 1).1
        positivity
      calc (1 / 2 : ℝ) * w0 p * p.2 0 * p.2 1 * (p.1 1) ^ 2 *
            (6 * (p.1 0) ^ 2 / ((t + p.1 0) * (2 * t + p.1 0) * (4 * t + p.1 0)))
          ≤ ((1 / 2 : ℝ) * (w0 p * (1 + p.1 0) ^ 2 * (1 + p.1 1) ^ 2)) * (6 * t⁻¹) :=
            mul_le_mul hprod hfrac (by positivity) (by positivity)
        _ = 3 * t⁻¹ * (w0 p * (1 + p.1 0) ^ 2 * (1 + p.1 1) ^ 2) := by ring
    have hbase := w0_mul_pow_le_baseFn hp
    have := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 3 * t⁻¹)
    linarith
  · have hnn : 0 ≤ baseFn p := baseFn_nonneg p
    positivity

private lemma coeff_bounds_dom {x0 x1 c1 c2 d1 A B : ℝ}
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hc10 : 0 ≤ c1) (hc12 : c1 ≤ 2)
    (hc20 : 0 ≤ c2) (hc21 : c2 ≤ 1) (hd1 : |d1| ≤ 1) :
    let U := (1 + x0) ^ 2 * (1 + x1) ^ 2
    let q0 := x0 ^ 2 * x1 ^ 2
    let q1 := x0 ^ 2 * (c1 * x1) + (c1 * x0) * x1 ^ 2
    let q2 := x0 ^ 2 * c2 + (c1 * x0) * (c1 * x1) + c2 * x1 ^ 2
    let q3 := (c1 * x0) * c2 + c2 * (c1 * x1)
    let q4 := c2 * c2
    let r0 := (1 / 2 : ℝ) * (x0 * x1 ^ 2 + x0 ^ 2 * x1)
    let r1 := (1 / 2 : ℝ) * (x0 * (c1 * x1) + d1 * x1 ^ 2 + (c1 * x0) * x1 + x0 ^ 2 * d1)
    let r2 := (1 / 2 : ℝ) * (x0 * c2 + d1 * (c1 * x1) + c2 * x1 + (c1 * x0) * d1)
    let r3 := (1 / 2 : ℝ) * (d1 * c2 + c2 * d1)
    let a0 := r0 - A * q0
    let a1 := r1 - (A * q1 + B * q0)
    let a2 := r2 - (A * q2 + B * q1)
    let a3 := r3 - (A * q3 + B * q2)
    let a4 := -(A * q4 + B * q3)
    let a5 := -(B * q4)
    |a0| + |a1| + |a2| + |a3| + |a4| + |a5| ≤ 20 * (|A| + |B| + 1) * U := by
  intro U q0 q1 q2 q3 q4 r0 r1 r2 r3 a0 a1 a2 a3 a4 a5
  have h1x0 : 1 ≤ (1 + x0) ^ 2 := by nlinarith
  have h1x1 : 1 ≤ (1 + x1) ^ 2 := by nlinarith
  have hx0_le : x0 ≤ (1 + x0) ^ 2 := by nlinarith
  have hx1_le : x1 ≤ (1 + x1) ^ 2 := by nlinarith
  have hx0s : x0 ^ 2 ≤ (1 + x0) ^ 2 := by nlinarith
  have hx1s : x1 ^ 2 ≤ (1 + x1) ^ 2 := by nlinarith
  have hU_ge1 : 1 ≤ U := by simpa [U] using mul_le_mul h1x0 h1x1 (by norm_num) (by positivity)
  have hU_x0 : x0 ≤ U := by
    calc x0 = x0 * 1 := (mul_one _).symm
      _ ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 := mul_le_mul hx0_le h1x1 (by norm_num) (by positivity)
  have hU_x1 : x1 ≤ U := by
    calc x1 = 1 * x1 := (one_mul _).symm
      _ ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 := mul_le_mul h1x0 hx1_le hx1 (by positivity)
  have hU_x0s : x0 ^ 2 ≤ U := by
    calc x0 ^ 2 = x0 ^ 2 * 1 := (mul_one _).symm
      _ ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 := mul_le_mul hx0s h1x1 (by norm_num) (by positivity)
  have hU_x1s : x1 ^ 2 ≤ U := by
    calc x1 ^ 2 = 1 * x1 ^ 2 := (one_mul _).symm
      _ ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 := mul_le_mul h1x0 hx1s (sq_nonneg _) (by positivity)
  have hU_x01 : x0 * x1 ≤ U := mul_le_mul hx0_le hx1_le hx1 (by positivity)
  have hU_x0s1 : x0 ^ 2 * x1 ≤ U := mul_le_mul hx0s hx1_le hx1 (by positivity)
  have hU_x01s : x0 * x1 ^ 2 ≤ U := mul_le_mul hx0_le hx1s (sq_nonneg _) (by positivity)
  have hU_x0s1s : x0 ^ 2 * x1 ^ 2 ≤ U := mul_le_mul hx0s hx1s (sq_nonneg _) (by positivity)
  have hq0 : |q0| ≤ U := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg x0) (sq_nonneg x1))]; exact hU_x0s1s
  have hq1 : |q1| ≤ 4 * U := by
    have hnn : 0 ≤ q1 := add_nonneg (mul_nonneg (sq_nonneg x0) (mul_nonneg hc10 hx1))
      (mul_nonneg (mul_nonneg hc10 hx0) (sq_nonneg x1))
    rw [abs_of_nonneg hnn]
    have t1 : x0 ^ 2 * (c1 * x1) ≤ 2 * (x0 ^ 2 * x1) := by
      have := mul_le_mul_of_nonneg_right hc12 (mul_nonneg (sq_nonneg x0) hx1)
      linarith
    have t2 : (c1 * x0) * x1 ^ 2 ≤ 2 * (x0 * x1 ^ 2) := by
      have := mul_le_mul_of_nonneg_right hc12 (mul_nonneg hx0 (sq_nonneg x1))
      linarith
    linarith
  have hq2 : |q2| ≤ 6 * U := by
    have hnn : 0 ≤ q2 := add_nonneg (add_nonneg (mul_nonneg (sq_nonneg x0) hc20)
      (mul_nonneg (mul_nonneg hc10 hx0) (mul_nonneg hc10 hx1))) (mul_nonneg hc20 (sq_nonneg x1))
    rw [abs_of_nonneg hnn]
    have t1 : x0 ^ 2 * c2 ≤ x0 ^ 2 := mul_le_of_le_one_right (sq_nonneg x0) hc21
    have t2 : (c1 * x0) * (c1 * x1) ≤ 4 * (x0 * x1) := by
      have : c1 * c1 ≤ 4 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right this (mul_nonneg hx0 hx1)
      linarith
    have t3 : c2 * x1 ^ 2 ≤ x1 ^ 2 := mul_le_of_le_one_left (sq_nonneg x1) hc21
    linarith
  have hq3 : |q3| ≤ 4 * U := by
    have hnn : 0 ≤ q3 := add_nonneg (mul_nonneg (mul_nonneg hc10 hx0) hc20)
      (mul_nonneg hc20 (mul_nonneg hc10 hx1))
    rw [abs_of_nonneg hnn]
    have t1 : (c1 * x0) * c2 ≤ 2 * x0 := by
      have : c1 * c2 ≤ 2 := by nlinarith
      nlinarith
    have t2 : c2 * (c1 * x1) ≤ 2 * x1 := by
      have : c2 * c1 ≤ 2 := by nlinarith
      nlinarith
    linarith
  have hq4 : |q4| ≤ U := by
    rw [abs_of_nonneg (mul_nonneg hc20 hc20)]
    have : c2 * c2 ≤ 1 := by nlinarith
    linarith
  have hr0 : |r0| ≤ U := by
    have hnn : 0 ≤ r0 := mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg hx0 (sq_nonneg x1)) (mul_nonneg (sq_nonneg x0) hx1))
    rw [abs_of_nonneg hnn]
    dsimp only [r0]; linarith
  have hr1 : |r1| ≤ 3 * U := by
    have hd_lo : -1 ≤ d1 := (abs_le.mp hd1).1
    have hd_hi : d1 ≤ 1 := (abs_le.mp hd1).2
    have hcx_le : c1 * (x0 * x1) ≤ 2 * U :=
      le_trans (mul_le_mul_of_nonneg_right hc12 (mul_nonneg hx0 hx1)) (by linarith)
    have hxc : 0 ≤ x0 * (c1 * x1) ∧ x0 * (c1 * x1) ≤ 2 * U :=
      ⟨by positivity, by linarith⟩
    have hcx : 0 ≤ (c1 * x0) * x1 ∧ (c1 * x0) * x1 ≤ 2 * U :=
      ⟨by positivity, by linarith⟩
    have hdx1_lo : -x1 ^ 2 ≤ d1 * x1 ^ 2 := by
      have := mul_le_mul_of_nonneg_right hd_lo (sq_nonneg x1); linarith
    have hdx1_hi : d1 * x1 ^ 2 ≤ x1 ^ 2 := by
      have := mul_le_mul_of_nonneg_right hd_hi (sq_nonneg x1); linarith
    have hdx0_lo : -x0 ^ 2 ≤ x0 ^ 2 * d1 := by
      have := mul_le_mul_of_nonneg_left hd_lo (sq_nonneg x0); linarith
    have hdx0_hi : x0 ^ 2 * d1 ≤ x0 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hd_hi (sq_nonneg x0); linarith
    rw [abs_le]; dsimp only [r1]; constructor <;> linarith
  have hr2 : |r2| ≤ 3 * U := by
    have hd_lo : -1 ≤ d1 := (abs_le.mp hd1).1
    have hd_hi : d1 ≤ 1 := (abs_le.mp hd1).2
    have h1 : 0 ≤ x0 * c2 ∧ x0 * c2 ≤ U :=
      ⟨mul_nonneg hx0 hc20, le_trans (mul_le_of_le_one_right hx0 hc21) hU_x0⟩
    have h2 : 0 ≤ c2 * x1 ∧ c2 * x1 ≤ U :=
      ⟨mul_nonneg hc20 hx1, le_trans (mul_le_of_le_one_left hx1 hc21) hU_x1⟩
    have hcx1_nn : 0 ≤ c1 * x1 := mul_nonneg hc10 hx1
    have hcx1_le : c1 * x1 ≤ 2 * U :=
      le_trans (mul_le_mul_of_nonneg_right hc12 hx1) (by linarith)
    have hcx0_nn : 0 ≤ c1 * x0 := mul_nonneg hc10 hx0
    have hcx0_le : c1 * x0 ≤ 2 * U :=
      le_trans (mul_le_mul_of_nonneg_right hc12 hx0) (by linarith)
    have h3_lo : -(c1 * x1) ≤ d1 * (c1 * x1) := by
      have := mul_le_mul_of_nonneg_right hd_lo hcx1_nn; linarith
    have h3_hi : d1 * (c1 * x1) ≤ c1 * x1 := by
      have := mul_le_mul_of_nonneg_right hd_hi hcx1_nn; linarith
    have h4_lo : -(c1 * x0) ≤ (c1 * x0) * d1 := by
      have := mul_le_mul_of_nonneg_left hd_lo hcx0_nn; linarith
    have h4_hi : (c1 * x0) * d1 ≤ c1 * x0 := by
      have := mul_le_mul_of_nonneg_left hd_hi hcx0_nn; linarith
    rw [abs_le]; dsimp only [r2]; constructor <;> linarith
  have hr3 : |r3| ≤ U := by
    have hd_lo : -1 ≤ d1 := (abs_le.mp hd1).1
    have hd_hi : d1 ≤ 1 := (abs_le.mp hd1).2
    have h1_lo : -c2 ≤ d1 * c2 := by
      have := mul_le_mul_of_nonneg_right hd_lo hc20; linarith
    have h1_hi : d1 * c2 ≤ c2 := by
      have := mul_le_mul_of_nonneg_right hd_hi hc20; linarith
    rw [abs_le]; dsimp only [r3]; constructor <;> linarith
  have ha0 : |a0| ≤ |r0| + |A| * |q0| := by
    calc |r0 - A * q0| ≤ |r0| + |A * q0| := abs_sub _ _
      _ = |r0| + |A| * |q0| := by rw [abs_mul A q0]
  have ha1 : |a1| ≤ |r1| + |A| * |q1| + |B| * |q0| := by
    calc |r1 - (A * q1 + B * q0)| ≤ |r1| + |A * q1 + B * q0| := abs_sub _ _
      _ ≤ |r1| + (|A * q1| + |B * q0|) := by linarith [abs_add_le (A * q1) (B * q0)]
      _ = |r1| + |A| * |q1| + |B| * |q0| := by rw [abs_mul A q1, abs_mul B q0]; ring
  have ha2 : |a2| ≤ |r2| + |A| * |q2| + |B| * |q1| := by
    calc |r2 - (A * q2 + B * q1)| ≤ |r2| + |A * q2 + B * q1| := abs_sub _ _
      _ ≤ |r2| + (|A * q2| + |B * q1|) := by linarith [abs_add_le (A * q2) (B * q1)]
      _ = |r2| + |A| * |q2| + |B| * |q1| := by rw [abs_mul A q2, abs_mul B q1]; ring
  have ha3 : |a3| ≤ |r3| + |A| * |q3| + |B| * |q2| := by
    calc |r3 - (A * q3 + B * q2)| ≤ |r3| + |A * q3 + B * q2| := abs_sub _ _
      _ ≤ |r3| + (|A * q3| + |B * q2|) := by linarith [abs_add_le (A * q3) (B * q2)]
      _ = |r3| + |A| * |q3| + |B| * |q2| := by rw [abs_mul A q3, abs_mul B q2]; ring
  have ha4 : |a4| ≤ |A| * |q4| + |B| * |q3| := by
    rw [abs_neg]
    calc |A * q4 + B * q3| ≤ |A * q4| + |B * q3| := abs_add_le _ _
      _ = |A| * |q4| + |B| * |q3| := by rw [abs_mul A q4, abs_mul B q3]
  have ha5 : |a5| ≤ |B| * |q4| := by
    rw [abs_neg, abs_mul B q4]
  have hA0 : |A| * |q0| ≤ |A| * U := mul_le_mul_of_nonneg_left hq0 (abs_nonneg A)
  have hA1 : |A| * |q1| ≤ 4 * (|A| * U) := by
    have := mul_le_mul_of_nonneg_left hq1 (abs_nonneg A); linarith
  have hA2 : |A| * |q2| ≤ 6 * (|A| * U) := by
    have := mul_le_mul_of_nonneg_left hq2 (abs_nonneg A); linarith
  have hA3 : |A| * |q3| ≤ 4 * (|A| * U) := by
    have := mul_le_mul_of_nonneg_left hq3 (abs_nonneg A); linarith
  have hA4 : |A| * |q4| ≤ |A| * U := mul_le_mul_of_nonneg_left hq4 (abs_nonneg A)
  have hB0 : |B| * |q0| ≤ |B| * U := mul_le_mul_of_nonneg_left hq0 (abs_nonneg B)
  have hB1 : |B| * |q1| ≤ 4 * (|B| * U) := by
    have := mul_le_mul_of_nonneg_left hq1 (abs_nonneg B); linarith
  have hB2 : |B| * |q2| ≤ 6 * (|B| * U) := by
    have := mul_le_mul_of_nonneg_left hq2 (abs_nonneg B); linarith
  have hB3 : |B| * |q3| ≤ 4 * (|B| * U) := by
    have := mul_le_mul_of_nonneg_left hq3 (abs_nonneg B); linarith
  have hB4 : |B| * |q4| ≤ |B| * U := mul_le_mul_of_nonneg_left hq4 (abs_nonneg B)
  have hAU_nn : 0 ≤ |A| * U := mul_nonneg (abs_nonneg A) (by positivity)
  have hBU_nn : 0 ≤ |B| * U := mul_nonneg (abs_nonneg B) (by positivity)
  have hU_nn : 0 ≤ U := by positivity
  have hrhs : 20 * (|A| + |B| + 1) * U = 20 * (|A| * U) + 20 * (|B| * U) + 20 * U := by ring
  linarith

private lemma exp_polyP_sub_sq_le {s u y0 y1 : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hu : 0 ≤ u)
    (hy0 : 0 ≤ y0 ∧ y0 ≤ 1) (hy1 : 0 ≤ y1 ∧ y1 ≤ 1) :
    |Real.exp (-2 * s * (y0 + y1)) * polyP u y0 y1 s - u ^ 2| ≤ 4 * s * (1 + u) ^ 2 := by
  let w := y0 + y1
  have hw0 : 0 ≤ w := by linarith
  have hw2 : w ≤ 2 := by linarith
  have he1 : Real.exp (-2 * s * w) ≤ 1 := by
    have : -2 * s * w = -(2 * s * w) := by ring
    rw [this]; exact exp_neg_le_one (by positivity)
  have he0 : 1 - 4 * s ≤ Real.exp (-2 * s * w) := by
    have : 1 - 2 * s * w ≤ Real.exp (-(2 * s * w)) := one_sub_le_exp_neg
    have harg : -2 * s * w = -(2 * s * w) := by ring
    rw [harg]; nlinarith
  have hP_lo : u ^ 2 ≤ polyP u y0 y1 s := by
    have h1 : u ≤ u + s * (1 - y0) := by nlinarith
    have h2 : u ≤ u + s * (1 - y1) := by nlinarith
    calc u ^ 2 = u * u := sq u
      _ ≤ (u + s * (1 - y0)) * (u + s * (1 - y1)) := mul_le_mul h1 h2 hu (by linarith)
  have hP_hi : polyP u y0 y1 s ≤ u ^ 2 + 2 * s * u + s ^ 2 := by
    have h1 : u + s * (1 - y0) ≤ u + s := by nlinarith
    have h2 : u + s * (1 - y1) ≤ u + s := by nlinarith
    have h20 : 0 ≤ u + s * (1 - y1) := by nlinarith
    calc (u + s * (1 - y0)) * (u + s * (1 - y1))
        ≤ (u + s) * (u + s) := mul_le_mul h1 h2 h20 (by linarith)
      _ = u ^ 2 + 2 * s * u + s ^ 2 := by ring
  have he_nn : 0 ≤ Real.exp (-2 * s * w) := le_of_lt (Real.exp_pos _)
  rw [abs_le]
  constructor
  · have hlo : (1 - 4 * s) * u ^ 2 ≤ Real.exp (-2 * s * w) * polyP u y0 y1 s := by
      by_cases h14 : 0 ≤ 1 - 4 * s
      · exact mul_le_mul he0 hP_lo (sq_nonneg u) he_nn
      · have h1 : (1 - 4 * s) * u ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg u)
        have h2 : 0 ≤ Real.exp (-2 * s * w) * polyP u y0 y1 s :=
          mul_nonneg he_nn (polyP_nonneg hu hy0.2 hy1.2 (le_of_lt hs0))
        linarith
    nlinarith
  · have h1 : Real.exp (-2 * s * w) * polyP u y0 y1 s ≤ 1 * (u ^ 2 + 2 * s * u + s ^ 2) :=
      mul_le_mul he1 hP_hi (polyP_nonneg hu hy0.2 hy1.2 (le_of_lt hs0)) (by norm_num)
    nlinarith

private lemma pointwise_lower_bound (A B : ℝ) {t : ℝ} (ht0 : 0 < t) (ht4 : 4 * t ≤ 1) (p : P2) :
    let g := fun s =>
      NovaesWeakCumulants.weight 2 s p * NovaesWeakCumulants.delay 2 s p.1 -
        (A + B * s) * NovaesWeakCumulants.weight 2 s p
    t ^ 2 * (singH t p - (30000 * (|A| + |B| + 1) * 6 ^ 6) * baseFn p) ≤
      2 * g t - 3 * g (2 * t) + g (4 * t) := by
  intro g
  by_cases hp : p ∈ dom2
  · have hx0 : 0 ≤ p.1 0 := hp.1 0
    have hx1 : 0 ≤ p.1 1 := hp.1 1
    have hy0 : 0 ≤ p.2 0 ∧ p.2 0 ≤ 1 := hp.2 0
    have hy1 : 0 ≤ p.2 1 ∧ p.2 1 ≤ 1 := hp.2 1
    let x0 := p.1 0
    let x1 := p.1 1
    let y0 := p.2 0
    let y1 := p.2 1
    have hy00 : 0 ≤ y0 := hy0.1
    have hy10 : 0 ≤ y1 := hy1.1
    let w := y0 + y1
    let c1 := 2 - y0 - y1
    let c2 := (1 - y0) * (1 - y1)
    let d1 := 1 - y0 - y1
    have hw0 : 0 ≤ w := by linarith
    have hw2 : w ≤ 2 := by linarith
    have hc10 : 0 ≤ c1 := by linarith
    have hc12 : c1 ≤ 2 := by linarith
    have hc20 : 0 ≤ c2 := mul_nonneg (by linarith) (by linarith)
    have hc21 : c2 ≤ 1 := by nlinarith
    have hd1 : |d1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    let U := (1 + x0) ^ 2 * (1 + x1) ^ 2
    have hU : 0 ≤ U := by positivity
    let q0 := x0 ^ 2 * x1 ^ 2
    let q1 := x0 ^ 2 * (c1 * x1) + (c1 * x0) * x1 ^ 2
    let q2 := x0 ^ 2 * c2 + (c1 * x0) * (c1 * x1) + c2 * x1 ^ 2
    let q3 := (c1 * x0) * c2 + c2 * (c1 * x1)
    let q4 := c2 * c2
    let r0 := (1 / 2 : ℝ) * (x0 * x1 ^ 2 + x0 ^ 2 * x1)
    let r1 := (1 / 2 : ℝ) * (x0 * (c1 * x1) + d1 * x1 ^ 2 + (c1 * x0) * x1 + x0 ^ 2 * d1)
    let r2 := (1 / 2 : ℝ) * (x0 * c2 + d1 * (c1 * x1) + c2 * x1 + (c1 * x0) * d1)
    let r3 := (1 / 2 : ℝ) * (d1 * c2 + c2 * d1)
    let a0 := r0 - A * q0
    let a1 := r1 - (A * q1 + B * q0)
    let a2 := r2 - (A * q2 + B * q1)
    let a3 := r3 - (A * q3 + B * q2)
    let a4 := -(A * q4 + B * q3)
    let a5 := -(B * q4)
    let Freg : ℝ → ℝ := fun s =>
      Real.exp (-2 * s * w) * (a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4 + a5 * s ^ 5)
    let errSing : ℝ → ℝ := fun s =>
      (1 / 2 : ℝ) * y0 * y1 * s ^ 2 *
        ((Real.exp (-2 * s * w) * polyP x1 y0 y1 s - x1 ^ 2) * (s + x0)⁻¹ +
         (Real.exp (-2 * s * w) * polyP x0 y0 y1 s - x0 ^ 2) * (s + x1)⁻¹)
    let mainSing : ℝ → ℝ := fun s =>
      (1 / 2 : ℝ) * y0 * y1 * s ^ 2 * (x1 ^ 2 * (s + x0)⁻¹ + x0 ^ 2 * (s + x1)⁻¹)
    have hg_eq : ∀ s : ℝ, 0 < s → g s = w0 p * (Freg s + errSing s + mainSing s) := by
      intro s hs
      simp only [g, weight_two_eq, delay_two_eq, hp, ite_true]
      have hP0 := polyP_div_eq (u := x0) (y0 := y0) (y1 := y1) hs hx0
      have hP1 := polyP_div_eq (u := x1) (y0 := y0) (y1 := y1) hs hx1
      have hP0_exp : polyP x0 y0 y1 s = x0 ^ 2 + c1 * x0 * s + c2 * s ^ 2 := by
        unfold polyP; simp only [c1, c2]; ring
      have hP1_exp : polyP x1 y0 y1 s = x1 ^ 2 + c1 * x1 * s + c2 * s ^ 2 := by
        unfold polyP; simp only [c1, c2]; ring
      have hstep : w0 p * Real.exp (-2 * s * (y0 + y1)) * polyP x0 y0 y1 s * polyP x1 y0 y1 s *
          ((1 / 2 : ℝ) * ((s + x0)⁻¹ + (s + x1)⁻¹)) =
          w0 p * Real.exp (-2 * s * w) * (1 / 2 : ℝ) *
            ((polyP x0 y0 y1 s * (s + x0)⁻¹) * polyP x1 y0 y1 s +
             polyP x0 y0 y1 s * (polyP x1 y0 y1 s * (s + x1)⁻¹)) := by
        simp only [w]; ring
      change w0 p * Real.exp (-2 * s * (y0 + y1)) * polyP x0 y0 y1 s * polyP x1 y0 y1 s *
          ((1 / 2 : ℝ) * ((s + x0)⁻¹ + (s + x1)⁻¹)) -
          (A + B * s) * (w0 p * Real.exp (-2 * s * (y0 + y1)) * polyP x0 y0 y1 s * polyP x1 y0 y1 s) = _
      rw [hstep, hP0, hP1]
      simp only [Freg, errSing, mainSing, a0, a1, a2, a3, a4, a5, r0, r1, r2, r3, q0, q1, q2, q3, q4]
      rw [hP0_exp, hP1_exp]
      simp only [w, d1]
      ring
    have ha_sum : |a0| + |a1| + |a2| + |a3| + |a4| + |a5| ≤ 20 * (|A| + |B| + 1) * U :=
      coeff_bounds_dom hx0 hx1 hc10 hc12 hc20 hc21 hd1
    have hFreg_bd : |2 * Freg t - 3 * Freg (2 * t) + Freg (4 * t)| ≤
        12000 * (|A| + |B| + 1) * U * t ^ 2 := by
      have hcan := exp_poly_cancel (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5)
        hw0 hw2 ht0 ht4
      have hmul := mul_le_mul_of_nonneg_left ha_sum (by positivity : 0 ≤ 600 * t ^ 2)
      linarith
    have herr_bd : ∀ s : ℝ, 0 < s → s ≤ 1 → |errSing s| ≤ 4 * U * s ^ 2 := by
      intro s hs0 hs1
      have hsub_bd : ∀ u : ℝ, 0 ≤ u → |Real.exp (-2 * s * w) * polyP u y0 y1 s - u ^ 2| ≤
          4 * s * (1 + u) ^ 2 :=
        fun u hu => exp_polyP_sub_sq_le hs0 hs1 hu hy0 hy1
      have hb0 := hsub_bd x1 hx1
      have hb1 := hsub_bd x0 hx0
      have hinv0 : s * (s + x0)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (by linarith : 0 < s + x0)]; linarith
      have hinv1 : s * (s + x1)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (by linarith : 0 < s + x1)]; linarith
      have ht0_bd : |(Real.exp (-2 * s * w) * polyP x1 y0 y1 s - x1 ^ 2) * (s + x0)⁻¹| * s ≤
          4 * s * (1 + x1) ^ 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < s + x0))]
        calc |Real.exp (-2 * s * w) * polyP x1 y0 y1 s - x1 ^ 2| * (s + x0)⁻¹ * s
            = |Real.exp (-2 * s * w) * polyP x1 y0 y1 s - x1 ^ 2| * (s * (s + x0)⁻¹) := by ring
          _ ≤ (4 * s * (1 + x1) ^ 2) * 1 :=
              mul_le_mul hb0 hinv0 (by positivity) (by positivity)
          _ = 4 * s * (1 + x1) ^ 2 := by ring
      have ht1_bd : |(Real.exp (-2 * s * w) * polyP x0 y0 y1 s - x0 ^ 2) * (s + x1)⁻¹| * s ≤
          4 * s * (1 + x0) ^ 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < s + x1))]
        calc |Real.exp (-2 * s * w) * polyP x0 y0 y1 s - x0 ^ 2| * (s + x1)⁻¹ * s
            = |Real.exp (-2 * s * w) * polyP x0 y0 y1 s - x0 ^ 2| * (s * (s + x1)⁻¹) := by ring
          _ ≤ (4 * s * (1 + x0) ^ 2) * 1 :=
              mul_le_mul hb1 hinv1 (by positivity) (by positivity)
          _ = 4 * s * (1 + x0) ^ 2 := by ring
      have hy01 : y0 * y1 ≤ 1 := le_trans (mul_le_of_le_one_left hy1.1 hy0.2) hy1.2
      have hUsum : (1 + x1) ^ 2 + (1 + x0) ^ 2 ≤ 2 * U := by
        have h10 : 1 ≤ (1 + x0) ^ 2 := one_le_pow₀ (by linarith)
        have h11 : 1 ≤ (1 + x1) ^ 2 := one_le_pow₀ (by linarith)
        have h1 : (1 + x1) ^ 2 ≤ U := by
          calc (1 + x1) ^ 2 = 1 * (1 + x1) ^ 2 := (one_mul _).symm
            _ ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 :=
              mul_le_mul_of_nonneg_right h10 (sq_nonneg _)
        have h2 : (1 + x0) ^ 2 ≤ U := by
          calc (1 + x0) ^ 2 = (1 + x0) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 :=
              mul_le_mul_of_nonneg_left h11 (sq_nonneg _)
        linarith
      dsimp only [errSing]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * y0 * y1 * s ^ 2)]
      have htri := abs_add_le
        ((Real.exp (-2 * s * w) * polyP x1 y0 y1 s - x1 ^ 2) * (s + x0)⁻¹)
        ((Real.exp (-2 * s * w) * polyP x0 y0 y1 s - x0 ^ 2) * (s + x1)⁻¹)
      have h1 : s * |(Real.exp (-2 * s * w) * polyP x1 y0 y1 s - x1 ^ 2) * (s + x0)⁻¹ +
          (Real.exp (-2 * s * w) * polyP x0 y0 y1 s - x0 ^ 2) * (s + x1)⁻¹| ≤
          4 * s * (1 + x1) ^ 2 + 4 * s * (1 + x0) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left htri (le_of_lt hs0)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 2 : ℝ) * y0 * y1 * s)
      have h3 : (1 / 2 : ℝ) * y0 * y1 * s * (4 * s * (1 + x1) ^ 2 + 4 * s * (1 + x0) ^ 2) =
          (2 * (y0 * y1)) * (((1 + x1) ^ 2 + (1 + x0) ^ 2) * s ^ 2) := by ring
      have h4 : (2 * (y0 * y1)) * (((1 + x1) ^ 2 + (1 + x0) ^ 2) * s ^ 2) ≤
          2 * (2 * U * s ^ 2) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hUsum (sq_nonneg s))
          (by positivity) (by norm_num)
      linarith
    have herr_comb : |2 * errSing t - 3 * errSing (2 * t) + errSing (4 * t)| ≤
        120 * U * t ^ 2 := by
      have e1 := herr_bd t ht0 (by linarith)
      have e2 := herr_bd (2 * t) (by linarith) (by linarith)
      have e4 := herr_bd (4 * t) (by linarith) (by linarith)
      have hA := abs_add_le (2 * errSing t - 3 * errSing (2 * t)) (errSing (4 * t))
      have hB := abs_sub (2 * errSing t) (3 * errSing (2 * t))
      rw [abs_mul (2 : ℝ) (errSing t), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hB
      rw [abs_mul (3 : ℝ) (errSing (2 * t)), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at hB
      have h2t : 4 * U * (2 * t) ^ 2 = 16 * (U * t ^ 2) := by ring
      have h4t : 4 * U * (4 * t) ^ 2 = 64 * (U * t ^ 2) := by ring
      have hUt : 0 ≤ U * t ^ 2 := mul_nonneg hU (sq_nonneg t)
      linarith
    have hmain_ge : w0 p * (2 * mainSing t - 3 * mainSing (2 * t) + mainSing (4 * t)) ≥
        t ^ 2 * singH t p := by
      have h3p0 := three_point_inv (u := x0) ht0 hx0
      have h3p1 := three_point_inv (u := x1) ht0 hx1
      have hnn1 : 0 ≤ (1 / 2 : ℝ) * w0 p * y0 * y1 * x0 ^ 2 *
          (6 * x1 ^ 2 / ((t + x1) * (2 * t + x1) * (4 * t + x1))) := by
        have hw := w0_nonneg p
        positivity
      have heq_main : w0 p * (2 * mainSing t - 3 * mainSing (2 * t) + mainSing (4 * t)) =
          t ^ 2 * ((1 / 2 : ℝ) * w0 p * y0 * y1 * x1 ^ 2 *
            (2 * (t + x0)⁻¹ - 12 * (2 * t + x0)⁻¹ + 16 * (4 * t + x0)⁻¹) +
          (1 / 2 : ℝ) * w0 p * y0 * y1 * x0 ^ 2 *
            (2 * (t + x1)⁻¹ - 12 * (2 * t + x1)⁻¹ + 16 * (4 * t + x1)⁻¹)) := by
        dsimp only [mainSing]; ring
      rw [heq_main, h3p0, h3p1]
      simp only [singH, hp, ite_true]
      have := mul_le_mul_of_nonneg_left hnn1 (sq_nonneg t)
      linarith
    rw [hg_eq t ht0, hg_eq (2 * t) (by linarith), hg_eq (4 * t) (by linarith)]
    have hsplit : 2 * (w0 p * (Freg t + errSing t + mainSing t)) -
        3 * (w0 p * (Freg (2 * t) + errSing (2 * t) + mainSing (2 * t))) +
        w0 p * (Freg (4 * t) + errSing (4 * t) + mainSing (4 * t)) =
        w0 p * (2 * Freg t - 3 * Freg (2 * t) + Freg (4 * t)) +
        w0 p * (2 * errSing t - 3 * errSing (2 * t) + errSing (4 * t)) +
        w0 p * (2 * mainSing t - 3 * mainSing (2 * t) + mainSing (4 * t)) := by ring
    rw [hsplit]
    have hw_nn : 0 ≤ w0 p := w0_nonneg p
    have hF_lo : -(12000 * (|A| + |B| + 1) * U * t ^ 2) ≤
        2 * Freg t - 3 * Freg (2 * t) + Freg (4 * t) := (abs_le.mp hFreg_bd).1
    have hE_lo : -(120 * U * t ^ 2) ≤
        2 * errSing t - 3 * errSing (2 * t) + errSing (4 * t) := (abs_le.mp herr_comb).1
    have hwU : w0 p * U ≤ 6 ^ 6 * baseFn p := by
      dsimp only [U]
      have := w0_mul_pow_le_baseFn hp
      linarith
    have h1 := mul_le_mul_of_nonneg_left hF_lo hw_nn
    have h2 := mul_le_mul_of_nonneg_left hE_lo hw_nn
    have hcoef : (12000 * (|A| + |B| + 1) + 120) * (w0 p * U) ≤
        30000 * (|A| + |B| + 1) * 6 ^ 6 * baseFn p := by
      have hAB : (0 : ℝ) ≤ |A| + |B| + 1 := by positivity
      have hAB1 : (1 : ℝ) ≤ |A| + |B| + 1 := by linarith [abs_nonneg A, abs_nonneg B]
      have h12 : 12000 * (|A| + |B| + 1) + 120 ≤ 30000 * (|A| + |B| + 1) := by linarith
      have hmul1 : (12000 * (|A| + |B| + 1) + 120) * (w0 p * U) ≤
          (30000 * (|A| + |B| + 1)) * (6 ^ 6 * baseFn p) :=
        mul_le_mul h12 hwU (by positivity) (by positivity)
      simpa [mul_assoc] using hmul1
    have hcoef_t := mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)
    have hsum_neg : w0 p * -(12000 * (|A| + |B| + 1) * U * t ^ 2) +
        w0 p * -(120 * U * t ^ 2) = -((12000 * (|A| + |B| + 1) + 120) * (w0 p * U) * t ^ 2) := by ring
    have hlhs_eq : t ^ 2 * (singH t p - 30000 * (|A| + |B| + 1) * 6 ^ 6 * baseFn p) =
        t ^ 2 * singH t p - 30000 * (|A| + |B| + 1) * 6 ^ 6 * baseFn p * t ^ 2 := by ring
    linarith only [h1, h2, hmain_ge, hcoef_t, hsum_neg, hlhs_eq]
  · have hgw : ∀ s, NovaesWeakCumulants.weight 2 s p = 0 := fun s => by
      rw [weight_two_eq]; simp [hp]
    simp only [g, hgw, zero_mul, mul_zero, sub_self, singH, baseFn, hp, ite_false]
    norm_num

private lemma integral_singH_lower_bound (m : ℕ) (_hm : 1 ≤ m) :
    let t : ℝ := (1 / 2 : ℝ) ^ m
    let c0 : ℝ := (3 / 25600 : ℝ) * Real.exp (-8)
    (m : ℝ) * c0 ≤ ∫ p : P2, singH t p ∂MeasureTheory.volume := by
  intro t c0
  have ht : 0 < t := by positivity
  have hint := integrable_singH ht
  have hnn : 0 ≤ᵐ[MeasureTheory.volume] singH t := Filter.Eventually.of_forall (singH_nonneg ht)
  let B : ℕ → Set P2 := fun k =>
    box4 ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k) 2 3 (1 / 4) (1 / 2) (3 / 4) 1
  let c1 : ℝ := (3 / 800 : ℝ) * Real.exp (-8)
  have hc1_nn : 0 ≤ c1 := by positivity
  let stepFn : ℕ → P2 → ENNReal := fun k =>
    (B k).indicator (fun _ => ENNReal.ofReal (c1 * (2 : ℝ) ^ k))
  have hle_pt : ∀ p : P2,
      (Finset.range m).sum (fun k => stepFn k p) ≤ ENNReal.ofReal (singH t p) := by
    intro p
    by_cases hex : ∃ k ∈ Finset.range m, p ∈ B k
    · rcases hex with ⟨k, hk, hpB⟩
      have huniq : ∀ j ∈ Finset.range m, j ≠ k → stepFn j p = 0 := by
        intro j _ hjk
        have hnot : p ∉ B j := by
          intro hpBj
          have hxk := (mem_box4_coords hpB).1
          have hxj := (mem_box4_coords hpBj).1
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (j + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            linarith
          · have hpow : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (k + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            linarith
        simp [stepFn, Set.indicator_of_notMem hnot]
      rw [Finset.sum_eq_single k (fun j hj hjk => huniq j hj hjk) (fun h => absurd hk h)]
      simp only [stepFn, Set.indicator_of_mem hpB]
      apply ENNReal.ofReal_le_ofReal
      rcases mem_box4_coords hpB with ⟨hx0, hx1, hy0, hy1⟩
      have hk_lt : k < m := Finset.mem_range.mp hk
      have ht_le_x0 : t ≤ p.1 0 := by
        have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (k + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have hx0_le1 : p.1 0 ≤ 1 := by
        have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hx0_pos : 0 < p.1 0 := lt_of_lt_of_le ht ht_le_x0
      have hdom : p ∈ dom2 := by
        refine ⟨?_, ?_⟩
        · intro i; fin_cases i
          · change 0 ≤ p.1 0; linarith
          · change 0 ≤ p.1 1; linarith
        · intro j; fin_cases j
          · change 0 ≤ p.2 0 ∧ p.2 0 ≤ 1; constructor <;> linarith
          · change 0 ≤ p.2 1 ∧ p.2 1 ≤ 1; constructor <;> linarith
      simp only [singH, hdom, ite_true]
      have hfrac : (2 : ℝ) ^ k / 5 ≤
          6 * (p.1 0) ^ 2 / ((t + p.1 0) * (2 * t + p.1 0) * (4 * t + p.1 0)) := by
        have hden : (t + p.1 0) * (2 * t + p.1 0) * (4 * t + p.1 0) ≤ 30 * (p.1 0) ^ 3 := by
          have h1 : t + p.1 0 ≤ 2 * p.1 0 := by linarith
          have h2 : 2 * t + p.1 0 ≤ 3 * p.1 0 := by linarith
          have h3 : 4 * t + p.1 0 ≤ 5 * p.1 0 := by linarith
          have h12 : (t + p.1 0) * (2 * t + p.1 0) ≤ 6 * (p.1 0) ^ 2 := by nlinarith
          nlinarith
        have hpos_den : 0 < (t + p.1 0) * (2 * t + p.1 0) * (4 * t + p.1 0) := by positivity
        have h2k : p.1 0 * (2 : ℝ) ^ k ≤ 1 := by
          have : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
            rw [← mul_pow]; norm_num
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hpos_den]
        have hstep1 : (2 : ℝ) ^ k * ((t + p.1 0) * (2 * t + p.1 0) * (4 * t + p.1 0)) ≤
            (2 : ℝ) ^ k * (30 * (p.1 0) ^ 3) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        have hstep2 : (2 : ℝ) ^ k * (30 * (p.1 0) ^ 3) = 30 * (p.1 0) ^ 2 * (p.1 0 * (2 : ℝ) ^ k) := by
          ring
        nlinarith [sq_nonneg (p.1 0)]
      have hw0_ge : Real.exp (-8) * (1 / 16 : ℝ) ≤ w0 p := by
        unfold w0
        have hexp : Real.exp (-8) ≤ Real.exp (-2 * (p.1 0 + p.1 1)) := by
          apply Real.exp_le_exp.mpr; linarith
        have hxd : (1 : ℝ) ≤ (p.1 0 - p.1 1) ^ 2 := by nlinarith
        have hyd : (1 / 16 : ℝ) ≤ (p.2 0 - p.2 1) ^ 2 := by nlinarith
        have h1 : Real.exp (-8) * 1 ≤ Real.exp (-2 * (p.1 0 + p.1 1)) * (p.1 0 - p.1 1) ^ 2 :=
          mul_le_mul hexp hxd (by norm_num) (le_of_lt (Real.exp_pos _))
        have h2 := mul_le_mul h1 hyd (by norm_num) (by positivity)
        linarith
      have hrest : (3 / 4 : ℝ) ≤ p.2 0 * p.2 1 * (p.1 1) ^ 2 := by
        have hy01 : 3 / 16 ≤ p.2 0 * p.2 1 := by nlinarith
        have hx1s : 4 ≤ (p.1 1) ^ 2 := by nlinarith
        nlinarith
      have hpre : (3 / 160 : ℝ) * Real.exp (-8) ≤
          (1 / 2 : ℝ) * w0 p * p.2 0 * p.2 1 * (p.1 1) ^ 2 := by
        have hmul := mul_le_mul hw0_ge hrest (by norm_num) (w0_nonneg p)
        nlinarith [Real.exp_pos (-8)]
      have hpre_nn : 0 ≤ (1 / 2 : ℝ) * w0 p * p.2 0 * p.2 1 * (p.1 1) ^ 2 := by
        have hw := w0_nonneg p
        have hy00 : 0 ≤ p.2 0 := by linarith
        have hy10 : 0 ≤ p.2 1 := by linarith
        positivity
      have hfinal := mul_le_mul hpre hfrac (by positivity) hpre_nn
      have hcoef : (3 / 160 : ℝ) * Real.exp (-8) * ((2 : ℝ) ^ k / 5) = c1 * (2 : ℝ) ^ k := by
        dsimp only [c1]; ring
      linarith
    · push Not at hex
      have hzero : (Finset.range m).sum (fun k => stepFn k p) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        simp [stepFn, Set.indicator_of_notMem (hex k hk)]
      rw [hzero]
      exact bot_le
  have hlint : (Finset.range m).sum (fun k => ∫⁻ p : P2, stepFn k p ∂MeasureTheory.volume) ≤
      ENNReal.ofReal (∫ p : P2, singH t p ∂MeasureTheory.volume) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
    calc (Finset.range m).sum (fun k => ∫⁻ p : P2, stepFn k p ∂MeasureTheory.volume)
        = ∫⁻ p : P2, (Finset.range m).sum (fun k => stepFn k p) ∂MeasureTheory.volume := by
          rw [MeasureTheory.lintegral_finsetSum]
          intro k _
          exact measurable_const.indicator (measurableSet_box4 _ _ _ _ _ _ _ _)
      _ ≤ ∫⁻ p : P2, ENNReal.ofReal (singH t p) ∂MeasureTheory.volume :=
          MeasureTheory.lintegral_mono hle_pt
  have hterm : ∀ k : ℕ,
      ∫⁻ p : P2, stepFn k p ∂MeasureTheory.volume = ENNReal.ofReal c0 := by
    intro k
    rw [MeasureTheory.lintegral_indicator_const (measurableSet_box4 _ _ _ _ _ _ _ _)]
    rw [volume_box4]
    have hdiff : (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [hdiff]
    have h32 : (3 : ℝ) - 2 = 1 := by norm_num
    have hq1 : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
    have hq2 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
    rw [h32, hq1, hq2]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 4 : ℝ))]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (k + 1))]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) * 1)]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c1 * (2 : ℝ) ^ k)]
    congr 1
    have hpow2 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1) = 1 / 2 := by
      rw [pow_succ]
      have : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      linarith
    dsimp only [c0, c1]
    calc c1 * (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (k + 1) * 1 * (1 / 4 * (1 / 4)))
        = c1 * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1)) * (1 / 16) := by ring
      _ = (3 / 800 : ℝ) * Real.exp (-8) * (1 / 2) * (1 / 16) := by rw [hpow2]
      _ = (3 / 25600 : ℝ) * Real.exp (-8) := by ring
  have hsum_eq : (Finset.range m).sum (fun k => ∫⁻ p : P2, stepFn k p ∂MeasureTheory.volume) =
      ENNReal.ofReal ((m : ℝ) * c0) := by
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  rw [hsum_eq] at hlint
  have hint_nn : 0 ≤ ∫ p : P2, singH t p ∂MeasureTheory.volume :=
    MeasureTheory.integral_nonneg (singH_nonneg ht)
  exact (ENNReal.ofReal_le_ofReal_iff hint_nn).mp hlint

private lemma cumulant_one_eq (M : ℕ) (γ : ℝ) :
    NovaesWeakCumulants.cumulant M 1 γ = NovaesWeakCumulants.moment M 1 γ := by
  unfold NovaesWeakCumulants.cumulant
  rw [NovaesWeakCumulants.fromMoments]
  simp

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  rcases h 2 1 (by omega) (by omega) with ⟨C, δ, hC, hδ, hbound⟩
  let A : ℝ := NovaesWeakCumulants.cumulant 2 1 0
  let B : ℝ := -((2 : ℝ) ^ 2 / 2 * NovaesWeakCumulants.cumulant 2 2 0)
  let Ibase : ℝ := ∫ p : P2, baseFn p ∂MeasureTheory.volume
  have hIbase_nn : 0 ≤ Ibase := MeasureTheory.integral_nonneg baseFn_nonneg
  let Zmax : ℝ := 6 ^ 6 * Ibase
  have hZmax_nn : 0 ≤ Zmax := by positivity
  let Khyp : ℝ := C * Zmax
  have hKhyp_nn : 0 ≤ Khyp := by positivity
  let Mtot : ℝ := 30000 * (|A| + |B| + 1) * 6 ^ 6
  let c0 : ℝ := (3 / 25600 : ℝ) * Real.exp (-8)
  have hc0_pos : 0 < c0 := by positivity
  let upper : ℝ := 30 * Khyp + Mtot * Ibase
  obtain ⟨m1, hm1⟩ := exists_nat_gt (upper / c0)
  obtain ⟨m2, hm2⟩ := exists_nat_gt (4 / δ)
  let m : ℕ := max (max m1 m2) 2
  have hm_ge1 : 1 ≤ m := le_trans (by omega : 1 ≤ 2) (le_max_right _ _)
  have hm_ge2 : 2 ≤ m := le_max_right _ _
  have hm_ge_m1 : m1 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm_ge_m2 : m2 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  let t : ℝ := (1 / 2 : ℝ) ^ m
  have ht0 : 0 < t := by positivity
  have ht4_le1 : 4 * t ≤ 1 := by
    have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge2
    norm_num at hpow
    linarith
  have ht4_lt_δ : 4 * t < δ := by
    have h2m : (m : ℝ) < (2 : ℝ) ^ m := by
      have : m < 2 ^ m := Nat.lt_two_pow_self
      exact_mod_cast this
    have h4δ : 4 / δ < (2 : ℝ) ^ m := lt_trans hm2 (lt_of_le_of_lt (Nat.cast_le.mpr hm_ge_m2) h2m)
    have hmul : 4 < (2 : ℝ) ^ m * δ := (div_lt_iff₀ hδ).mp h4δ
    have ht_inv : t = ((2 : ℝ) ^ m)⁻¹ := by
      dsimp only [t]; rw [one_div, inv_pow]
    rw [ht_inv]
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos2]
    linarith
  let f : ℝ → ℝ := fun s =>
    (∫ p : P2, NovaesWeakCumulants.weight 2 s p * NovaesWeakCumulants.delay 2 s p.1 ∂MeasureTheory.volume) -
      (A + B * s) * (∫ p : P2, NovaesWeakCumulants.weight 2 s p ∂MeasureTheory.volume)
  have hf_bd : ∀ s : ℝ, 0 < s → s ≤ 1 → s < δ → |f s| ≤ Khyp * s ^ 2 := by
    intro s hs0 hs1 hsδ
    have hZpos : 0 < ∫ p : P2, NovaesWeakCumulants.weight 2 s p ∂MeasureTheory.volume :=
      integral_weight_two_pos (le_of_lt hs0) hs1
    have hZle : ∫ p : P2, NovaesWeakCumulants.weight 2 s p ∂MeasureTheory.volume ≤ Zmax := by
      calc ∫ p : P2, NovaesWeakCumulants.weight 2 s p ∂MeasureTheory.volume
          ≤ ∫ p : P2, 6 ^ 6 * baseFn p ∂MeasureTheory.volume :=
            MeasureTheory.integral_mono (integrable_weight_two (le_of_lt hs0) hs1)
              (integrable_baseFn.const_mul (6 ^ 6 : ℝ))
              (fun p => weight_two_le_baseFn (le_of_lt hs0) hs1 p)
        _ = Zmax := MeasureTheory.integral_const_mul (6 ^ 6 : ℝ) baseFn
    have hb := hbound s hs0 hsδ
    rw [cumulant_one_eq] at hb
    unfold NovaesWeakCumulants.moment at hb
    simp only [pow_one] at hb
    have hsub_eq : f s =
        ((∫ p : P2, NovaesWeakCumulants.weight 2 s p * NovaesWeakCumulants.delay 2 s p.1 ∂MeasureTheory.volume) /
          (∫ p : P2, NovaesWeakCumulants.weight 2 s p ∂MeasureTheory.volume) - (A + B * s)) *
          (∫ p : P2, NovaesWeakCumulants.weight 2 s p ∂MeasureTheory.volume) := by
      have hne : (∫ p : P2, NovaesWeakCumulants.weight 2 s p ∂MeasureTheory.volume) ≠ 0 := ne_of_gt hZpos
      dsimp only [f]
      field_simp [hne]
    rw [hsub_eq, abs_mul, abs_of_pos hZpos]
    have hb' : |(∫ p : P2, NovaesWeakCumulants.weight 2 s p * NovaesWeakCumulants.delay 2 s p.1 ∂MeasureTheory.volume) /
        (∫ p : P2, NovaesWeakCumulants.weight 2 s p ∂MeasureTheory.volume) - (A + B * s)| ≤ C * s ^ 2 := by
      dsimp only [A, B]
      convert hb using 2
      ring
    calc |(∫ p : P2, NovaesWeakCumulants.weight 2 s p * NovaesWeakCumulants.delay 2 s p.1 ∂MeasureTheory.volume) /
            (∫ p : P2, NovaesWeakCumulants.weight 2 s p ∂MeasureTheory.volume) - (A + B * s)| *
            (∫ p : P2, NovaesWeakCumulants.weight 2 s p ∂MeasureTheory.volume)
        ≤ (C * s ^ 2) * Zmax := mul_le_mul hb' hZle (le_of_lt hZpos) (by positivity)
      _ = Khyp * s ^ 2 := by dsimp only [Khyp]; ring
  have hup_f : 2 * f t - 3 * f (2 * t) + f (4 * t) ≤ 30 * Khyp * t ^ 2 := by
    have b1 := hf_bd t ht0 (by linarith) (by linarith)
    have b2 := hf_bd (2 * t) (by linarith) (by linarith) (by linarith)
    have b4 := hf_bd (4 * t) (by linarith) ht4_le1 ht4_lt_δ
    have h1 := (abs_le.mp b1).2
    have h2 := (abs_le.mp b2).1
    have h4 := (abs_le.mp b4).2
    nlinarith
  let g : ℝ → P2 → ℝ := fun s p =>
    NovaesWeakCumulants.weight 2 s p * NovaesWeakCumulants.delay 2 s p.1 -
      (A + B * s) * NovaesWeakCumulants.weight 2 s p
  have hg_int : ∀ s : ℝ, 0 < s → s ≤ 1 → MeasureTheory.Integrable (g s) MeasureTheory.volume := by
    intro s hs0 hs1
    exact (integrable_weight_delay_two hs0 hs1).sub
      ((integrable_weight_two (le_of_lt hs0) hs1).const_mul (A + B * s))
  have hf_eq_int : ∀ s : ℝ, 0 < s → s ≤ 1 → f s = ∫ p : P2, g s p ∂MeasureTheory.volume := by
    intro s hs0 hs1
    dsimp only [f, g]
    rw [MeasureTheory.integral_sub (integrable_weight_delay_two hs0 hs1)
      ((integrable_weight_two (le_of_lt hs0) hs1).const_mul (A + B * s))]
    rw [MeasureTheory.integral_const_mul]
  have hcomb_int : 2 * f t - 3 * f (2 * t) + f (4 * t) =
      ∫ p : P2, (2 * g t p - 3 * g (2 * t) p + g (4 * t) p) ∂MeasureTheory.volume := by
    rw [hf_eq_int t ht0 (by linarith), hf_eq_int (2 * t) (by linarith) (by linarith),
      hf_eq_int (4 * t) (by linarith) ht4_le1]
    have i1 := (hg_int t ht0 (by linarith)).const_mul (2 : ℝ)
    have i2 := (hg_int (2 * t) (by linarith) (by linarith)).const_mul (3 : ℝ)
    have i4 := hg_int (4 * t) (by linarith) ht4_le1
    have i12 : MeasureTheory.Integrable (fun x => 2 * g t x - 3 * g (2 * t) x) MeasureTheory.volume :=
      i1.sub i2
    rw [← MeasureTheory.integral_const_mul (2 : ℝ), ← MeasureTheory.integral_const_mul (3 : ℝ),
      ← MeasureTheory.integral_sub i1 i2, ← MeasureTheory.integral_add i12 i4]
  have hlo_int : t ^ 2 * ((∫ p : P2, singH t p ∂MeasureTheory.volume) - Mtot * Ibase) ≤
      2 * f t - 3 * f (2 * t) + f (4 * t) := by
    rw [hcomb_int]
    have iL : MeasureTheory.Integrable
        (fun p : P2 => t ^ 2 * (singH t p - Mtot * baseFn p)) MeasureTheory.volume :=
      ((integrable_singH ht0).sub (integrable_baseFn.const_mul Mtot)).const_mul (t ^ 2)
    have iR : MeasureTheory.Integrable
        (fun p : P2 => 2 * g t p - 3 * g (2 * t) p + g (4 * t) p) MeasureTheory.volume :=
      (((hg_int t ht0 (by linarith)).const_mul 2).sub
        ((hg_int (2 * t) (by linarith) (by linarith)).const_mul 3)).add
        (hg_int (4 * t) (by linarith) ht4_le1)
    have hmono := MeasureTheory.integral_mono iL iR (pointwise_lower_bound A B ht0 ht4_le1)
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub (integrable_singH ht0) (integrable_baseFn.const_mul Mtot),
      MeasureTheory.integral_const_mul] at hmono
    exact hmono
  have hsing_le : ∫ p : P2, singH t p ∂MeasureTheory.volume ≤ upper := by
    have h1 : t ^ 2 * ((∫ p : P2, singH t p ∂MeasureTheory.volume) - Mtot * Ibase) ≤
        t ^ 2 * (30 * Khyp) := by linarith
    have h2 : (∫ p : P2, singH t p ∂MeasureTheory.volume) - Mtot * Ibase ≤ 30 * Khyp :=
      le_of_mul_le_mul_left h1 (sq_pos_of_pos ht0)
    dsimp only [upper]
    linarith
  have hsing_ge : (m : ℝ) * c0 ≤ ∫ p : P2, singH t p ∂MeasureTheory.volume :=
    integral_singH_lower_bound m hm_ge1
  have hm_big : upper < (m : ℝ) * c0 := by
    have h1 : upper / c0 < (m : ℝ) := lt_of_lt_of_le hm1 (Nat.cast_le.mpr hm_ge_m1)
    exact (div_lt_iff₀ hc0_pos).mp h1
  linarith
