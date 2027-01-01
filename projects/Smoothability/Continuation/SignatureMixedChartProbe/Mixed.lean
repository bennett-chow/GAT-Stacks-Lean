import Continuation.SignatureRoughTestDecomposition.Decomposition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Fixed global smooth tensor probes for the first-order mixed term of the local rough equation. -/

noncomputable section
open Bundle Filter Set MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology Distributions BigOperators

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The preferred coordinates on a compact patch have a single global smooth extension of
their germ. The same extension works for all subsequent test functions and tensor inputs. -/
theorem exists_smooth_extChartAt_germ (a : M) {K : Set M} (hK : IsCompact K)
    (hs : K ⊆ (extChartAt I a).source) :
    ∃ F : C^∞⟮I, M; 𝓘(ℝ, E), E⟯, ∀ x ∈ K,
      (F : M → E) =ᶠ[𝓝 x] (extChartAt I a : M → E) := by
  let χ := extChartAt I a
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK (isOpen_extChartAt_source a) hs
  obtain ⟨ρ, hρ, hzero, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    I hK.isClosed hKL (n := ⊤)
  have hρs : tsupport (ρ : M → ℝ) ⊆ χ.source := by
    apply Subset.trans _ hLU
    exact closure_minimal (fun x hx => by
      by_contra hn
      exact hx (hzero x hn)) hL.isClosed
  let F := fun x => ρ x • χ x
  have hF : ContMDiff I 𝓘(ℝ, E) ∞ F := by
    intro x
    by_cases hx : x ∈ χ.source
    · apply (ρ.contMDiff x).smul
      apply contMDiffAt_extChartAt'
      simpa only [χ, extChartAt_source] using hx
    · apply (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hρs h))] with y hy
      change ρ y • χ y = 0
      rw [show ρ y = 0 from hy, zero_smul]
  refine ⟨⟨F, hF⟩, fun x hx => ?_⟩
  filter_upwards [eventually_nhdsSet_iff_forall.mp hρ x hx] with y hy
  change ρ y • χ y = χ y
  rw [hy, one_smul]

end Smoothability

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mvfderiv_germ {x : M} {κ θ : M → ℝ} (he : κ =ᶠ[𝓝 x] θ) :
    mvfderiv I κ x = mvfderiv I θ x := by
  unfold mvfderiv
  rw [he.mfderiv_eq, he.self_of_nhds]
  rfl

private theorem grad_comp (g : SmoothRiemannianMetric I M)
    (F : C^∞⟮I, M; 𝓘(ℝ, E), E⟯) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : M) :
    gradientFun g (φ ∘ F) x = ∑ j, lineDeriv ℝ φ (F x) (b j) •
      gradientFun g ((b.coord j) ∘ F) x := by
  apply (metricFlatEquiv g x).injective
  simp only [gradientFun_eq, metricSharp_eq, LinearEquiv.apply_symm_apply,
    _root_.map_sum, _root_.map_smul]
  ext v
  let z := mvfderiv I (F : M → E) x v
  have hd := (hφ.differentiable (by simp)).differentiableAt (x := F x)
  have hF := F.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hj (j : Fin (Module.finrank ℝ E)) :
      mvfderiv I ((b.coord j) ∘ F) x v = b.coord j z :=
    TauCeti.mvfderiv_comp_apply_of_differentiableAt
      ((b.coord j).toContinuousLinearMap.differentiableAt) hF v |>.trans
        (congrArg (fun L : E →L[ℝ] ℝ => L z) (b.coord j).toContinuousLinearMap.hasFDerivAt.fderiv)
  have hav := congrArg (fun w => fderiv ℝ φ (F x) w) (b.sum_repr z)
  simp only [_root_.map_sum, _root_.map_smul, smul_eq_mul] at hav
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_coe, hj, hd.lineDeriv_eq_fderiv]
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hd hF v]
  simpa only [z, Module.Basis.coord_apply, mul_comm] using hav.symm

variable [T2Space M] [CompactSpace M]
attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
private theorem target_of_patch (a : M) {K : Set M}
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) {Ω : Opens E}
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) : (Ω : Set E) ⊆ (extChartAt I a).target := by
  have hs : K ⊆ (extChartAt I a).source := by
    simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  exact hΩ.trans (image_subset_iff.mpr ((extChartAt I a).mapsTo.mono_left hs))

omit [CompactSpace M] in
private theorem grad_chart_expansion (g : SmoothRiemannianMetric I M) (a : M)
    {K : Set M} (hs : K ⊆ (extChartAt I a).source)
    {Ω : Opens E} (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
    (ht : (Ω : Set E) ⊆ (extChartAt I a).target) (F : C^∞⟮I, M; 𝓘(ℝ, E), E⟯)
    (hF : ∀ x ∈ K, (F : M → E) =ᶠ[𝓝 x] (extChartAt I a : M → E))
    (φ : 𝓓(Ω, ℝ)) (x : M) :
    let b := Module.finBasis ℝ E
    let κ := Smoothability.chartTestPullback a ht φ
    let P := fun j => Smoothability.chartTestPullback a ht (TestFunction.lineDerivCLM ℝ (b j) φ)
    gradientFun g κ x = ∑ j, P j x • gradientFun g ((b.coord j) ∘ F) x := by
  classical
  let b := Module.finBasis ℝ E
  let χ := extChartAt I a
  let Q := Smoothability.chartTestPullback a ht
  let Dj (j : Fin (Module.finrank ℝ E)) : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (b j) φ
  have htK : χ.source ∩ χ ⁻¹' (Ω : Set E) ⊆ K := by
    intro z hz
    obtain ⟨w, hw, heq⟩ := hΩ hz.2
    exact (χ.injOn (hs hw) hz.1 heq) ▸ hw
  by_cases hx : x ∈ K
  · have hsource := hs hx
    have hd : (Q φ : M → ℝ) =ᶠ[𝓝 x] (φ ∘ F) := by
      filter_upwards [(isOpen_extChartAt_source (I := I) a).mem_nhds hsource, hF x hx] with y hy he
      change (if y ∈ (extChartAt I a).source then φ (extChartAt I a y) else 0) = φ (F y)
      rw [ite_eq_left hy, he]
    have hval (j : Fin (Module.finrank ℝ E)) : Q (Dj j) x = lineDeriv ℝ φ (F x) (b j) := by
      rw [(hF x hx).self_of_nhds]
      change (if x ∈ χ.source then Dj j (χ x) else 0) = _
      rw [ite_eq_left hsource]
      exact TestFunction.lineDerivCLM_apply_of_le (by simp)
    change gradientFun g (Q φ) x = ∑ j, Q (Dj j) x • gradientFun g ((b.coord j) ∘ F) x
    simp_rw [hval]
    calc
      _ = gradientFun g (φ ∘ F) x := by rw [gradientFun_eq, gradientFun_eq, mvfderiv_germ hd]
      _ = _ := grad_comp g F b φ φ.contDiff x
  · have hnot (θ : 𝓓(Ω, ℝ)) : x ∉ tsupport (Q θ : M → ℝ) :=
      fun h => hx (htK ((Smoothability.chartTestPullback_spec a ht θ).1 h))
    have he : (Q φ : M → ℝ) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp (hnot φ)
    have hzero : gradientFun g (Q φ) x = 0 := by
      rw [gradientFun_eq, metricSharp_eq, mvfderiv_germ he, mvfderiv_const]
      exact (metricFlatEquiv g x).symm.map_zero
    change gradientFun g (Q φ) x = ∑ j, Q (Dj j) x • gradientFun g ((b.coord j) ∘ F) x
    simp only [hzero, show ∀ j, Q (Dj j) x = 0 from fun j =>
      image_eq_zero_of_notMem_tsupport (hnot (Dj j)), zero_smul, Finset.sum_const_zero]

/-- Fixed smooth probes obtained by differentiating the original tensor along gradients of
extended chart coordinates recover the entire mixed term for every compact chart test. -/
theorem exists_chart_mixed_tensor_probes (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (Ω : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let b := Module.finBasis ℝ E
    let ht := target_of_patch a ha hΩ
    let χ := extChartAt I a
    let μ := b.addHaar.restrict Ω
    let δ := fun y => TauCeti.chartVolumeDensity (I := I) a (χ.symm y)
    ∃ N : Fin (Module.finrank ℝ E) → Tensor0SField ∞ k (I := I) (M := M),
      ∀ (φ : 𝓓(Ω, ℝ)) (u : TensorL2 0 k g),
        let κ := Smoothability.chartTestPullback a ht φ
        let Nκ := metricCovariantAlong g B ⟨gradientFun g κ, gradientFun_smooth g κ.contMDiff⟩
        inner ℝ u (SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k Nκ)) =
          ∑ j, ∫ y, δ y * lineDeriv ℝ φ y (b j) *
            tensorL2ChartObservation g (N j) a hK ha Ω hΩ u y ∂μ := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := Module.finBasis ℝ E
  let ht := target_of_patch a ha hΩ
  let χ := extChartAt I a
  let μ := b.addHaar.restrict Ω
  let δ := fun y => TauCeti.chartVolumeDensity (I := I) a (χ.symm y)
  have hs : K ⊆ χ.source := by
    simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  obtain ⟨F, hF⟩ := Smoothability.exists_smooth_extChartAt_germ a hK hs
  let c (j : Fin (Module.finrank ℝ E)) := (b.coord j).toContinuousLinearMap
  let ℓ (j : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    ⟨(c j) ∘ F, (c j).contDiff.contMDiff.comp F.contMDiff⟩
  let X (j : Fin (Module.finrank ℝ E)) : ContMDiffSection I E ∞ (TangentSpace I) :=
    ⟨gradientFun g (ℓ j), gradientFun_smooth g (ℓ j).contMDiff⟩
  let N := fun j => metricCovariantAlong g B (X j)
  refine ⟨N, fun φ u => ?_⟩
  let κ := Smoothability.chartTestPullback a ht φ
  let Dj (j : Fin (Module.finrank ℝ E)) : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (b j) φ
  let P := fun j => Smoothability.chartTestPullback a ht (Dj j)
  let S := fun j => tensor0SFieldSmulByFun ∞ (P j : M → ℝ) (P j).contMDiff (N j)
  let Nκ := metricCovariantAlong g B ⟨gradientFun g κ, gradientFun_smooth g κ.contMDiff⟩
  have hfield : Nκ = ∑ j, S j := by
    let (x : M) : NormedAddCommGroup (TangentSpace I x) := tangentSpaceNormedAddCommGroup x
    let (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
    apply ContMDiffSection.ext
    intro x
    rw [ContMDiffSection.finset_sum_apply]
    change (LeviCivita g).multilinear k (fun y => B y) x (gradientFun g κ x) =
      ∑ j, (P j x) • ((LeviCivita g).multilinear k (fun y => B y) x (X j x))
    have he := grad_chart_expansion g a hs hΩ ht F hF φ x
    change gradientFun g κ x = ∑ j, P j x • X j x at he
    rw [he, _root_.map_sum]
    simp only [_root_.map_smul]
  let T := (SmoothCcTensor.toL2 (g := g) (r := 0) (s := k)).toLinearMap.comp
    (smoothCovariantFieldToTensor g k)
  change inner ℝ u (T Nκ) = ∑ j, _
  rw [hfield, _root_.map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨hp, hv⟩ := Smoothability.chartTestPullback_spec a ht (Dj j)
  have h := (tensorL2_inner_scalar_test_eq_chartIntegral g (N j) a hK ha Ω hΩ
    (P j) (P j).contMDiff hp u).2
  apply h.trans
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
  have hd : P j (χ.symm y) = lineDeriv ℝ φ y (b j) :=
    (hv y hy).trans (TestFunction.lineDerivCLM_apply_of_le (by simp))
  change δ y * P j (χ.symm y) * _ = δ y * lineDeriv ℝ φ y (b j) * _
  rw [hd]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
