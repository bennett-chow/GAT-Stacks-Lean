import IndexTheory.Analysis.TwoFormHeatKernelSmoothness
import DifferentialGeometry.Analysis.Spectral.Tensor.SmoothSection.CompactChartJetBound
import DifferentialGeometry.Analysis.Sobolev.Embedding.Reverse.HebeyToHilbertSobolev
import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds
import DifferentialGeometry.Analysis.Calculus.Smoothness.Tsum

/-!
# Chart coordinates of differential forms and their derivative bounds

* `form_chart_component`: the coordinates of a `k`-form in the bundle trivialization of
  `Λᵏ T*M` at a chart centre `α` (in the elementary covector basis) are DifferentialGeometry's raw
  chart components of the associated covariant tensor.
* `exists_form_chartJet_bound`: on a compact subset of a chart, every coordinate derivative of the
  chart components of a `k`-form is bounded by `C √A` whenever `|∇ʲ a|² ≤ A` pointwise for
  `j ≤ J` (with `C, J` depending only on the chart, the component, the order and the compact set).
-/

noncomputable section

open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace ModeSeries

open Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-! ### Coordinates of forms in the form-bundle trivialization -/

/- Pasted: private in `IndexTheory.Analysis.TwoFormHeatKernelSmoothness`. -/
private theorem ms_elementary_basis_repr {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {d k : ℕ}
    (B : Module.Basis (Fin d) ℝ X) (a : X [⋀^Fin k]→L[ℝ] ℝ) (P : Fin k ↪o Fin d) :
    (ContinuousAlternatingMap.elementaryCovectorBasis B).repr a P = a (B ∘ P) := by
  classical
  have h := congrArg (fun v : X [⋀^Fin k]→L[ℝ] ℝ => v (B ∘ P))
    ((ContinuousAlternatingMap.elementaryCovectorBasis B).sum_repr a)
  have hd (Q : Fin k ↪o Fin d) :
      Fin.multiKroneckerDelta (⇑Q) (⇑P) = if Q = P then (1 : ℝ) else 0 := by
    split_ifs with hQP
    · subst Q
      simpa using Fin.multiKroneckerDelta_comp_perm (R := ℝ) P.injective (Equiv.refl (Fin k))
    · exact Fin.multiKroneckerDelta_eq_zero (Equiv.Perm.orderEmb_ne_comp_perm hQP)
  simpa only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.elementaryCovectorBasis_apply,
    ContinuousAlternatingMap.elementaryCovector_basis_eval B B.cDualBasis B.cDualBasis_apply_self,
    hd, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using h

/-- The elementary covector basis of the model fibre `Λᵏ E*`, indexed by increasing `k`-tuples. -/
def formModelBasis (k : ℕ) :
    Module.Basis (Fin k ↪o Fin (Module.finrank ℝ E)) ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  ContinuousAlternatingMap.elementaryCovectorBasis
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)

/-- The trivialization of `Λᵏ T*M` at a chart centre. -/
abbrev formTriv (k : ℕ) (α : M) :=
  trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) α

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [T2Space M] in
theorem formTriv_base {k : ℕ} {α x : M} (hx : x ∈ (chartAt H α).source) :
    x ∈ (formTriv (I := I) k α).baseSet := by
  change x ∈ (chartAt H α).source ∩ Set.univ
  exact ⟨hx, Set.mem_univ x⟩

omit [I.Boundaryless] [T2Space M] in
/-- **Trivialization coordinates of a form are its raw chart components.** -/
theorem form_chart_component (g : SmoothRiemannianMetric I M) {k : ℕ}
    (a : DifferentialForm I M k) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (P : Fin k ↪o Fin (Module.finrank ℝ E)) :
    (formModelBasis k).repr ((formTriv (I := I) k α).continuousLinearMapAt ℝ x (a x)) P =
      tensorChartComponentRaw g 0 k (smoothFormToTensor g a) α Fin.elim0 P x := by
  rw [formModelBasis, ms_elementary_basis_repr,
    (formTriv (I := I) k α).continuousLinearMapAt_apply_of_mem ℝ (formTriv_base hx)]
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply]
  rw [tensorChartComponentRaw_eq_chartFrame g 0 k (smoothFormToTensor g a) α hx Fin.elim0 P]
  change (a x) (fun j => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber α (P j) x) =
    (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (chartFrameBasisModel (I := I) (M := M) α x 0 Fin.elim0)) •
      (a x) (fun j => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber α (P j) x)
  erw [MixedSection.eval₀_apply, chartFrameBasisModel_apply, Fin.prod_univ_zero, one_smul]

/-! ### Chart derivative bounds from pointwise covariant bounds -/

section Jet

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- A pointwise bound `|T|² ≤ A` gives `‖T‖_{L²} ≤ √A √vol(M)`. -/
theorem tensorL2Norm_le_of_fiberNormSq_le (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : SmoothCcTensor g 0 s) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ x, riemannianFiberNormSq (I := I) (M := M) g 0 s x (T.toSection x) ≤ A) :
    tensorL2Norm (I := I) (M := M) g 0 s T.toFun ≤
      Real.sqrt A * Real.sqrt ((riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ) := by
  let : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hsq := tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq (I := I) (M := M) g s T
  have hint : ∫ x, riemannianFiberNormSq (I := I) (M := M) g 0 s x (T.toSection x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g ≤
      ∫ _x, A ∂riemannianVolumeMeasure (I := I) (M := M) g :=
    integral_mono (integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g 0 s T)
      (integrable_const A) h
  rw [integral_const, smul_eq_mul] at hint
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq (tensorL2Norm_nonneg (I := I) (M := M) g 0 s _)]
  apply Real.sqrt_le_sqrt
  rw [hsq]
  linarith [hint]

/-- **Chart derivatives of a form from its covariant jets.** -/
theorem exists_form_chartJet_bound (g : SmoothRiemannianMetric I M) (k : ℕ) (α : M)
    (P : Fin k → Fin (Module.finrank ℝ E)) (m : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ J : ℕ, ∀ (a : DifferentialForm I M k) (A : ℝ), 0 ≤ A →
      (∀ j ≤ J, ∀ x, riemannianFiberNormSq (I := I) (M := M) g 0 (k + j) x
        ((iteratedCovGrad g 0 k j (smoothFormToTensor g a)).toSection x) ≤ A) →
      ∀ z ∈ K, ‖iteratedFDeriv ℝ m
        (tensorComponentEuclideanChart g 0 k (smoothFormToTensor g a) α Fin.elim0 P) z‖ ≤
          C * Real.sqrt A := by
  set kk := Module.finrank ℝ E + m + 1 with hkk
  have hsup : 2 * kk > Module.finrank ℝ E + 2 * m := by omega
  obtain ⟨C₀, hC₀, hchart⟩ := rawPullR_jet_le g 0 k α Fin.elim0 P m kk hsup hK hKsub
  obtain ⟨C₁, hC₁, hHs⟩ := exists_toHs_norm_le_iteratedCovGrad_tensorL2Norm_sum g 0 k (2 * kk)
  set V := Real.sqrt ((riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ)
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  refine ⟨C₀ * C₁ * ((2 * (2 * kk) + 1 : ℕ) : ℝ) * V, by positivity, 2 * (2 * kk),
    fun a A hA hjet z hz => ?_⟩
  set S := smoothFormToTensor g a
  have hterm : ∀ j ∈ Finset.range (2 * (2 * kk) + 1),
      tensorL2Norm (I := I) (M := M) g 0 (k + j) (iteratedCovGrad g 0 k j S).toFun ≤
        Real.sqrt A * V := fun j hj =>
    tensorL2Norm_le_of_fiberNormSq_le g _ hA
      (hjet j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hsum : ∑ j ∈ Finset.range (2 * (2 * kk) + 1),
      tensorL2Norm (I := I) (M := M) g 0 (k + j) (iteratedCovGrad g 0 k j S).toFun ≤
        ((2 * (2 * kk) + 1 : ℕ) : ℝ) * (Real.sqrt A * V) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hA' : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
  calc _ ≤ C₀ * ‖IntrinsicSobolev.SmoothCcTensor.toHs (2 * kk) S‖ := hchart S z hz
    _ ≤ C₀ * (C₁ * (((2 * (2 * kk) + 1 : ℕ) : ℝ) * (Real.sqrt A * V))) :=
        mul_le_mul_of_nonneg_left ((hHs S).trans (mul_le_mul_of_nonneg_left hsum hC₁)) hC₀
    _ = _ := by ring

end Jet

/-! ### Smoothness of chart-level mode series -/

section ChartSeries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {ι : Type*}

/- Pasted: private in `IndexTheory.Analysis.TwoFormHeatKernelSmoothness`. -/
private theorem ms_norm_iteratedFDeriv_comp_contraction_le
    {X' Y : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X' → ℝ} {O : Set X'}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (L : Y →L[ℝ] X') (hL : ‖L‖ ≤ 1)
    (m : ℕ) {z : Y} (hz : L z ∈ O) :
    ‖iteratedFDeriv ℝ m (f ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ m f (L z)‖ := by
  have hpre := hO.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hf hO.uniqueDiffOn
    hpre.uniqueDiffOn hz (i := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hpre hz,
    iteratedFDerivWithin_of_isOpen m hO hz] at he
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg L) (fun _ _ => hL))

omit [FiniteDimensional ℝ X] in
/-- Leibniz bound for `a(u) F(z)` on `X × ℝ`. -/
theorem norm_iteratedFDeriv_pair_mul_le {O : Set X} {U : Set ℝ} (hO : IsOpen O) (hU : IsOpen U)
    {F : X → ℝ} {a : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F O) (ha : ContDiffOn ℝ ∞ a U) (m : ℕ)
    {q : X × ℝ} (hq : q ∈ O ×ˢ U) :
    ‖iteratedFDeriv ℝ m (fun q : X × ℝ => a q.2 * F q.1) q‖ ≤
      ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) * ‖iteratedFDeriv ℝ l a q.2‖ *
        ‖iteratedFDeriv ℝ (m - l) F q.1‖ := by
  have hO' : IsOpen (O ×ˢ U) := hO.prod hU
  have hf : ContDiffOn ℝ ∞ (fun q : X × ℝ => a q.2) (O ×ˢ U) :=
    ha.comp contDiffOn_snd (fun _ h => h.2)
  have hh : ContDiffOn ℝ ∞ (fun q : X × ℝ => F q.1) (O ×ˢ U) :=
    hF.comp contDiffOn_fst (fun _ h => h.1)
  have hb := norm_iteratedFDerivWithin_mul_le hf hh hO'.uniqueDiffOn hq
    (n := m) (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hO' hq] at hb
  refine hb.trans (Finset.sum_le_sum fun l _ => ?_)
  have hl : ‖iteratedFDeriv ℝ l (fun q : X × ℝ => a q.2) q‖ ≤ ‖iteratedFDeriv ℝ l a q.2‖ :=
    ms_norm_iteratedFDeriv_comp_contraction_le hU ha (ContinuousLinearMap.snd ℝ X ℝ)
      (ContinuousLinearMap.norm_snd_le ..) l hq.2
  have hr : ‖iteratedFDeriv ℝ (m - l) (fun q : X × ℝ => F q.1) q‖ ≤
      ‖iteratedFDeriv ℝ (m - l) F q.1‖ :=
    ms_norm_iteratedFDeriv_comp_contraction_le hO hF (ContinuousLinearMap.fst ℝ X ℝ)
      (ContinuousLinearMap.norm_fst_le ..) (m - l) hq.1
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) hr
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

/-- **Chart-level mode series are smooth.** If the chart functions `Fᵢ` have derivatives
bounded by `C (1 + |wᵢ|)^N` on compact sets and the coefficients `aᵢ` have derivatives
summable against every power of `1 + |wᵢ|` on compact sets, then `Σᵢ aᵢ(u) Fᵢ(z)` is smooth. -/
theorem chartSeries_contDiffAt {O : Set X} {U : Set ℝ} (hO : IsOpen O) (hU : IsOpen U)
    (F : ι → X → ℝ) (a : ι → ℝ → ℝ) (w : ι → ℝ)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) O) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hFb : ∀ (m : ℕ) (K : Set X), IsCompact K → K ⊆ O → ∃ C : ℝ, ∃ N : ℕ,
      ∀ i, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (F i) z‖ ≤ C * (1 + |w i|) ^ N)
    (hab : ∀ (m N : ℕ) (L : Set ℝ), IsCompact L → L ⊆ U → ∃ b : ι → ℝ,
      Summable (fun i => b i * (1 + |w i|) ^ N) ∧
        ∀ i, ∀ u ∈ L, ‖iteratedFDeriv ℝ m (a i) u‖ ≤ b i)
    {q₀ : X × ℝ} (hq₀ : q₀ ∈ O ×ˢ U) :
    ContDiffAt ℝ ∞ (fun q : X × ℝ => ∑' i, a i q.2 * F i q.1) q₀ := by
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hO q₀.1 hq₀.1
  obtain ⟨s, hs, hbs⟩ := Metric.isOpen_iff.mp hU q₀.2 hq₀.2
  set K := Metric.closedBall q₀.1 (r / 2)
  set L := Metric.closedBall q₀.2 (s / 2)
  have hKO : K ⊆ O := fun x hx => hbr (by
    rw [Metric.mem_ball]; have := Metric.mem_closedBall.mp hx; linarith)
  have hLU : L ⊆ U := fun x hx => hbs (by
    rw [Metric.mem_ball]; have := Metric.mem_closedBall.mp hx; linarith)
  choose C N hC using fun l : ℕ => hFb l K (isCompact_closedBall _ _) hKO
  choose b hbs' hbb using fun (j n : ℕ) => hab j n L (isCompact_closedBall _ _) hLU
  set S := Metric.ball q₀.1 (r / 2) ×ˢ Metric.ball q₀.2 (s / 2) with hS
  have hSo : IsOpen S := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hSsub : S ⊆ O ×ˢ U := fun q hq =>
    ⟨hKO (Metric.ball_subset_closedBall hq.1), hLU (Metric.ball_subset_closedBall hq.2)⟩
  have hq₀S : q₀ ∈ S := ⟨Metric.mem_ball_self (half_pos hr), Metric.mem_ball_self (half_pos hs)⟩
  let v : ℕ → ι → ℝ := fun m i => ∑ l ∈ Finset.range (m + 1),
    ((m.choose l : ℝ) * C (m - l)) * (b l (N (m - l)) i * (1 + |w i|) ^ (N (m - l)))
  have hv : ∀ m, Summable (v m) := fun m =>
    summable_sum fun l _ => (hbs' l (N (m - l))).mul_left _
  have hterm : ∀ i, ContDiffOn ℝ ∞ (fun q : X × ℝ => a i q.2 * F i q.1) S := fun i =>
    (((ha i).comp contDiffOn_snd (fun _ h => h.2)).mul
      ((hF i).comp contDiffOn_fst (fun _ h => h.1))).mono hSsub
  have hbound : ∀ (m : ℕ) (i : ι) (q : X × ℝ), q ∈ S →
      ‖iteratedFDeriv ℝ m (fun q : X × ℝ => a i q.2 * F i q.1) q‖ ≤ v m i := by
    intro m i q hq
    refine (norm_iteratedFDeriv_pair_mul_le hO hU (hF i) (ha i) m (hSsub hq)).trans
      (Finset.sum_le_sum fun l _ => ?_)
    have h1 := hbb l (N (m - l)) i q.2 (Metric.ball_subset_closedBall hq.2)
    have h2 := hC (m - l) i q.1 (Metric.ball_subset_closedBall hq.1)
    have hb0 : 0 ≤ b l (N (m - l)) i := (norm_nonneg _).trans h1
    calc (m.choose l : ℝ) * ‖iteratedFDeriv ℝ l (a i) q.2‖ * ‖iteratedFDeriv ℝ (m - l) (F i) q.1‖
        ≤ (m.choose l : ℝ) * b l (N (m - l)) i * (C (m - l) * (1 + |w i|) ^ (N (m - l))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) hb0)
      _ = _ := by ring
  have hc := DifferentialGeometry.Analysis.contDiffOn_tsum (v := v) hSo.uniqueDiffOn
    ((convex_ball _ _).prod (convex_ball _ _)) hterm (fun k _ => hv k)
    (fun k i q hq _ => by
      rw [iteratedFDerivWithin_of_isOpen k hSo hq]
      exact hbound k i q hq) hq₀S
  exact hc.contDiffAt (hSo.mem_nhds hq₀S)

end ChartSeries

end ModeSeries

end IndexTheory

end
