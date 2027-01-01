import IndexTheory.Analysis.ModeSeriesChart
import IndexTheory.Geometry.CollarForms

/-!
# Smoothness of mode series on `M × ℝ`

For smooth `k`-forms `φᵢ` on a closed manifold `M` whose covariant jets are bounded by
polynomials in weights `wᵢ`, and smooth coefficients `aᵢ` on an open set `U ⊆ ℝ` whose derivatives
are summable against every power of `1 + |wᵢ|` on compact subsets of `U`, the series
`Σᵢ aᵢ(u) φᵢ(y)` (each `φᵢ` lifted along `M × ℝ → M`) converges at every point of `M × U` and
defines a smooth section of `Λᵏ T*(M × ℝ)` over `M × U` (`contMDiffOn_modeSeries`). For
`U = ℝ` it is a differential form (`modeSeriesForm`) whose slices are `Σᵢ aᵢ(s) φᵢ`.

The proof works in a chart around each point: near `y₀` every form is `Σ_P c_P θ_P` for cut-off
coordinate frame forms `θ_P`, with coefficients the raw chart components; the chart series
`Σᵢ aᵢ(u) c_{i,P}(z)` is smooth by `chartSeries_contDiffAt`.
-/

noncomputable section

open Bundle Manifold DifferentialGeometry MeasureTheory Set Filter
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

/-! ### Cut-off coordinate frame forms -/

/-- A fixed smooth bump function at `α`. -/
def frameBump (α : M) : SmoothBumpFunction I α := Classical.arbitrary _

omit [CompactSpace M] [I.Boundaryless] in
theorem frameForm_contMDiff (k : ℕ) (α : M) (P : Fin k ↪o Fin (Module.finrank ℝ E)) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) y
        ((frameBump (I := I) α : M → ℝ) y • (formTriv (I := I) k α).symmL ℝ y (formModelBasis k P))) := by
  intro x
  by_cases hx : x ∈ (chartAt H α).source
  · have hb : x ∈ (formTriv (I := I) k α).baseSet := formTriv_base hx
    have hs : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (fun y => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
          (E := fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) y
          ((formTriv (I := I) k α).symmL ℝ y (formModelBasis k P))) x := by
      apply ((formTriv (I := I) k α).contMDiffAt_section_iff hb).mpr
      apply (contMDiffAt_const (c := formModelBasis (E := E) k P)).congr_of_eventuallyEq
      filter_upwards [(formTriv (I := I) k α).open_baseSet.mem_nhds hb] with y hy
      rw [← (formTriv (I := I) k α).continuousLinearMapAt_apply_of_mem ℝ hy,
        (formTriv (I := I) k α).continuousLinearMapAt_symmL hy]
    exact ((frameBump (I := I) α).contMDiff x).smul_section hs
  · have hz : x ∉ tsupport (frameBump (I := I) α : M → ℝ) := fun h =>
      hx ((frameBump (I := I) α).tsupport_subset_chartAt_source h)
    have he : (frameBump (I := I) α : M → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    apply ((Bundle.contMDiff_zeroSection ℝ
      (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (IB := I) (n := ∞)) x).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    rw [hy, Pi.zero_apply, zero_smul]
    rfl

/-- The cut-off coordinate frame `k`-form `θ_P = χ_α · (e_α)⁻¹(dx^P)` at a chart centre `α`. -/
def frameForm (k : ℕ) (α : M) (P : Fin k ↪o Fin (Module.finrank ℝ E)) :
    DifferentialForm I M k :=
  ⟨fun y => (frameBump (I := I) α : M → ℝ) y • (formTriv (I := I) k α).symmL ℝ y (formModelBasis k P),
    frameForm_contMDiff k α P⟩

omit [CompactSpace M] [I.Boundaryless] in
theorem frameForm_apply (k : ℕ) (α : M) (P : Fin k ↪o Fin (Module.finrank ℝ E)) (y : M) :
    frameForm (I := I) k α P y =
      (frameBump (I := I) α : M → ℝ) y • (formTriv (I := I) k α).symmL ℝ y (formModelBasis k P) := rfl

omit [I.Boundaryless] in
/-- Near `α`, every form is the sum of its raw chart components times the frame forms. -/
theorem form_eq_sum_frameForm (g : SmoothRiemannianMetric I M) {k : ℕ}
    (a : DifferentialForm I M k) (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    (h1 : (frameBump (I := I) α : M → ℝ) y = 1) :
    a y = ∑ P : Fin k ↪o Fin (Module.finrank ℝ E),
      tensorChartComponentRaw g 0 k (smoothFormToTensor g a) α Fin.elim0 P y •
      frameForm (I := I) k α P y := by
  have hb := formTriv_base (I := I) (k := k) hy
  conv_lhs => rw [← (formTriv (I := I) k α).symmL_continuousLinearMapAt (R := ℝ) hb (a y)]
  rw [← (formModelBasis k).sum_repr ((formTriv (I := I) k α).continuousLinearMapAt ℝ y (a y)),
    map_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [map_smul, form_chart_component g a α hy P, frameForm_apply, h1, one_smul]

omit [I.Boundaryless] in
/-- The lifted form decomposes the same way. -/
theorem lift_eq_sum_frameForm (g : SmoothRiemannianMetric I M) {k : ℕ}
    (a : DifferentialForm I M k) (α : M) {p : M × ℝ} (hy : p.1 ∈ (chartAt H α).source)
    (h1 : (frameBump (I := I) α : M → ℝ) p.1 = 1) :
    Collar.lift a p = ∑ P : Fin k ↪o Fin (Module.finrank ℝ E),
      tensorChartComponentRaw g 0 k (smoothFormToTensor g a) α Fin.elim0 P p.1 •
      Collar.lift (frameForm (I := I) k α P) p := by
  ext v
  simp only [Collar.lift, DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [form_eq_sum_frameForm g a α hy h1]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

/-! ### The mode series -/

section Series

variable [NeZero (Module.finrank ℝ E)] {ι : Type*}

/-- Covariant jets of the forms `φᵢ` bounded by polynomials in the weights `wᵢ`. -/
def JetPolyBounded (g : SmoothRiemannianMetric I M) {k : ℕ} (φ : ι → DifferentialForm I M k)
    (w : ι → ℝ) : Prop :=
  ∀ J : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ i, ∀ j ≤ J, ∀ x,
    riemannianFiberNormSq (I := I) (M := M) g 0 (k + j) x
      ((iteratedCovGrad g 0 k j (smoothFormToTensor g (φ i))).toSection x) ≤
        C * (1 + |w i|) ^ N

/-- Coefficients whose derivatives are summable against every power of `1 + |wᵢ|`, locally
uniformly on `U`. -/
def CoeffRapid (a : ι → ℝ → ℝ) (w : ι → ℝ) (U : Set ℝ) : Prop :=
  ∀ (m N : ℕ) (L : Set ℝ), IsCompact L → L ⊆ U → ∃ b : ι → ℝ,
    Summable (fun i => b i * (1 + |w i|) ^ N) ∧
      ∀ i, ∀ u ∈ L, ‖iteratedFDeriv ℝ m (a i) u‖ ≤ b i

private theorem ms_chart_bound (g : SmoothRiemannianMetric I M) {k : ℕ}
    {φ : ι → DifferentialForm I M k} {w : ι → ℝ} (hφ : JetPolyBounded g φ w) (α : M)
    (P : Fin k → Fin (Module.finrank ℝ E)) (m : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) (hK : IsCompact K)
    (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ i, ∀ z ∈ K, ‖iteratedFDeriv ℝ m
      (tensorComponentEuclideanChart g 0 k (smoothFormToTensor g (φ i)) α Fin.elim0 P) z‖ ≤
        C * (1 + |w i|) ^ N := by
  obtain ⟨C₁, hC₁, J, hjet⟩ := exists_form_chartJet_bound g k α P m hK hKsub
  obtain ⟨C₂, hC₂, N, hφJ⟩ := hφ J
  refine ⟨C₁ * Real.sqrt C₂, N, fun i z hz => ?_⟩
  have ht : 1 ≤ (1 + |w i|) ^ N := one_le_pow₀ (by linarith [abs_nonneg (w i)])
  have h := hjet (φ i) (C₂ * (1 + |w i|) ^ N) (by positivity) (fun j hj x => hφJ i j hj x) z hz
  have hs : Real.sqrt ((1 + |w i|) ^ N) ≤ (1 + |w i|) ^ N := by
    calc Real.sqrt ((1 + |w i|) ^ N) ≤ Real.sqrt (((1 + |w i|) ^ N) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (1 + |w i|) ^ N := Real.sqrt_sq (by positivity)
  rw [Real.sqrt_mul hC₂] at h
  calc _ ≤ C₁ * (Real.sqrt C₂ * Real.sqrt ((1 + |w i|) ^ N)) := h
    _ ≤ C₁ * (Real.sqrt C₂ * (1 + |w i|) ^ N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) hC₁
    _ = _ := by ring

private theorem ms_summable (g : SmoothRiemannianMetric I M) {k : ℕ}
    {φ : ι → DifferentialForm I M k} {w : ι → ℝ} (hφ : JetPolyBounded g φ w)
    {a : ι → ℝ → ℝ} {U : Set ℝ} (hab : CoeffRapid a w U) (α : M)
    (P : Fin k → Fin (Module.finrank ℝ E)) {y : M} (hy : y ∈ (chartAt H α).source)
    {u : ℝ} (hu : u ∈ U) :
    Summable (fun i => a i u *
      tensorChartComponentRaw g 0 k (smoothFormToTensor g (φ i)) α Fin.elim0 P y) := by
  set z := toEuclidean (E := E) (extChartAt I α y)
  have hz : z ∈ chartTargetEuclid (I := I) (M := M) α :=
    ⟨extChartAt I α y, (extChartAt I α).map_source (by rwa [extChartAt_source]), rfl⟩
  obtain ⟨C, N, hC⟩ := ms_chart_bound g hφ α P 0 {z} isCompact_singleton
    (Set.singleton_subset_iff.mpr hz)
  obtain ⟨b, hb, hbb⟩ := hab 0 N {u} isCompact_singleton (Set.singleton_subset_iff.mpr hu)
  refine Summable.of_norm_bounded ((hb.mul_left |C|)) fun i => ?_
  have h1 := hbb i u rfl
  have h2 := hC i z rfl
  rw [norm_iteratedFDeriv_zero] at h1 h2
  have he : tensorComponentEuclideanChart g 0 k (smoothFormToTensor g (φ i)) α Fin.elim0 P z =
      tensorChartComponentRaw g 0 k (smoothFormToTensor g (φ i)) α Fin.elim0 P y := by
    simp only [z, tensorComponentEuclideanChart, Function.comp_apply,
      symm_toEuclidean_symm_toEuclidean_extChartAt α hy]
  rw [he] at h2
  rw [norm_mul]
  have hb0 : 0 ≤ b i := (norm_nonneg _).trans h1
  calc ‖a i u‖ * ‖tensorChartComponentRaw g 0 k (smoothFormToTensor g (φ i)) α Fin.elim0 P y‖
      ≤ b i * (C * (1 + |w i|) ^ N) := mul_le_mul h1 h2 (norm_nonneg _) hb0
    _ ≤ b i * (|C| * (1 + |w i|) ^ N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) hb0
    _ = |C| * (b i * (1 + |w i|) ^ N) := by ring

/-- The pointwise value of the mode series `Σᵢ aᵢ(u) φᵢ(y)` on `M × ℝ` (lifted forms). -/
def modeSeriesAt {k : ℕ} (φ : ι → DifferentialForm I M k) (a : ι → ℝ → ℝ) (p : M × ℝ) :
    TangentSpace (I.prod 𝓘(ℝ, ℝ)) p [⋀^Fin k]→L[ℝ] ℝ :=
  ∑' i, a i p.2 • Collar.lift (φ i) p

private theorem ms_local (g : SmoothRiemannianMetric I M) {k : ℕ}
    {φ : ι → DifferentialForm I M k} {w : ι → ℝ} (hφ : JetPolyBounded g φ w)
    {a : ι → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hab : CoeffRapid a w U) {p₀ : M × ℝ} (hp₀ : p₀.2 ∈ U) :
    HasSum (fun i => a i p₀.2 • Collar.lift (φ i) p₀) (modeSeriesAt φ a p₀) ∧
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, (E × ℝ) [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' ((E × ℝ) [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun q : M × ℝ => TangentSpace (I.prod 𝓘(ℝ, ℝ)) q [⋀^Fin k]→L[ℝ] ℝ) p
        (modeSeriesAt φ a p)) p₀ := by
  set α := p₀.1
  let raw : ι → (Fin k ↪o Fin (Module.finrank ℝ E)) → M → ℝ := fun i P y =>
    tensorChartComponentRaw g 0 k (smoothFormToTensor g (φ i)) α Fin.elim0 P y
  let G : (Fin k ↪o Fin (Module.finrank ℝ E)) → M × ℝ → ℝ := fun P p =>
    ∑' i, a i p.2 * raw i P p.1
  -- the good neighbourhood
  have hsrc : (chartAt H α).source ∈ 𝓝 α := (chartAt H α).open_source.mem_nhds (mem_chart_source H α)
  have hone : ∀ᶠ y in 𝓝 α, (frameBump (I := I) α : M → ℝ) y = 1 :=
    (frameBump (I := I) α).eventuallyEq_one
  have hnear : ∀ᶠ p in 𝓝 p₀, p.1 ∈ (chartAt H α).source ∧
      (frameBump (I := I) α : M → ℝ) p.1 = 1 ∧ p.2 ∈ U :=
    ((continuousAt_fst.eventually (Filter.inter_mem hsrc hone)).and
      (continuousAt_snd.eventually (hU.mem_nhds hp₀))).mono fun p hp => ⟨hp.1.1, hp.1.2, hp.2⟩
  have hsum : ∀ p : M × ℝ, p.1 ∈ (chartAt H α).source → (frameBump (I := I) α : M → ℝ) p.1 = 1 →
      p.2 ∈ U → HasSum (fun i => a i p.2 • Collar.lift (φ i) p)
        (∑ P, G P p • Collar.lift (frameForm (I := I) k α P) p) := by
    intro p h1 h2 h3
    have hterm : ∀ i, a i p.2 • Collar.lift (φ i) p =
        ∑ P, (a i p.2 * raw i P p.1) • Collar.lift (frameForm (I := I) k α P) p := by
      intro i
      rw [lift_eq_sum_frameForm g (φ i) α h1 h2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun P _ => by rw [smul_smul]
    simp_rw [hterm]
    exact hasSum_sum fun P _ =>
      (ms_summable g hφ hab α P h1 h3).hasSum.smul_const _
  have hval : ∀ᶠ p in 𝓝 p₀, modeSeriesAt φ a p =
      ∑ P, G P p • Collar.lift (frameForm (I := I) k α P) p :=
    hnear.mono fun p hp => (hsum p hp.1 hp.2.1 hp.2.2).tsum_eq
  have h₀ := hnear.self_of_nhds
  refine ⟨(hval.self_of_nhds) ▸ hsum p₀ h₀.1 h₀.2.1 h₀.2.2, ?_⟩
  -- smoothness of the coefficients `G P`
  have hG : ∀ P, ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (G P) p₀ := by
    intro P
    let F : ι → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun i =>
      tensorComponentEuclideanChart g 0 k (smoothFormToTensor g (φ i)) α Fin.elim0 P
    have hz₀ : toEuclidean (E := E) (extChartAt I α α) ∈ chartTargetEuclid (I := I) (M := M) α :=
      ⟨extChartAt I α α, mem_extChartAt_target α, rfl⟩
    have hser := chartSeries_contDiffAt (chartTargetEuclid_isOpen (I := I) (M := M) α) hU F a w
      (fun i => rawPullR_contDiffOn g 0 k (smoothFormToTensor g (φ i)) α Fin.elim0 P) ha
      (fun m K hK hKsub => ms_chart_bound g hφ α P m K hK hKsub) hab
      (q₀ := (toEuclidean (E := E) (extChartAt I α α), p₀.2)) ⟨hz₀, hp₀⟩
    have hψ : ContMDiffAt (I.prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) × ℝ) ∞
        (fun p : M × ℝ => (toEuclidean (E := E) (extChartAt I α p.1), p.2)) p₀ :=
      ContMDiffAt.prodMk_space
        ((toEuclidean (E := E)).contDiff.contMDiff.contMDiffAt.comp p₀
          ((contMDiffAt_extChartAt (x := α)).comp p₀ contMDiffAt_fst))
        contMDiffAt_snd
    refine (hser.contMDiffAt.comp p₀ hψ).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with p hp
    simp only [G, raw, Function.comp_apply, F, tensorComponentEuclideanChart,
      symm_toEuclidean_symm_toEuclidean_extChartAt α hp.1]
  refine (ContMDiffAt.sum_section (s := Finset.univ) fun P _ =>
    (hG P).smul_section ((Collar.lift (frameForm (I := I) k α P)).contMDiff p₀)).congr_of_eventuallyEq ?_
  filter_upwards [hval] with p hp
  rw [hp]
  rfl

/-- **Mode series converge pointwise on `M × U`.** -/
theorem hasSum_modeSeries (g : SmoothRiemannianMetric I M) {k : ℕ}
    {φ : ι → DifferentialForm I M k} {w : ι → ℝ} (hφ : JetPolyBounded g φ w)
    {a : ι → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hab : CoeffRapid a w U) {p : M × ℝ} (hp : p.2 ∈ U) :
    HasSum (fun i => a i p.2 • Collar.lift (φ i) p) (modeSeriesAt φ a p) :=
  (ms_local g hφ hU ha hab hp).1

/-- **Mode series are smooth on `M × U`.** -/
theorem contMDiffOn_modeSeries (g : SmoothRiemannianMetric I M) {k : ℕ}
    {φ : ι → DifferentialForm I M k} {w : ι → ℝ} (hφ : JetPolyBounded g φ w)
    {a : ι → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hab : CoeffRapid a w U) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, (E × ℝ) [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' ((E × ℝ) [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun q : M × ℝ => TangentSpace (I.prod 𝓘(ℝ, ℝ)) q [⋀^Fin k]→L[ℝ] ℝ) p
        (modeSeriesAt φ a p)) (univ ×ˢ U) :=
  fun _ hp => (ms_local g hφ hU ha hab hp.2).2.contMDiffWithinAt

end Series

/-! ### Mode series on all of `M × ℝ` -/

section Global

variable [NeZero (Module.finrank ℝ E)] {ι : Type*}

/-- **The mode series as a differential form on `M × ℝ`** (coefficients smooth on `ℝ`). -/
def modeSeriesForm (g : SmoothRiemannianMetric I M) {k : ℕ} (φ : ι → DifferentialForm I M k)
    (w : ι → ℝ) (hφ : JetPolyBounded g φ w) (a : ι → ℝ → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hab : CoeffRapid a w univ) : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) k :=
  ⟨modeSeriesAt φ a, fun p =>
    (ms_local g hφ isOpen_univ (fun i => (ha i).contDiffOn) hab (mem_univ p.2)).2⟩

theorem modeSeriesForm_apply (g : SmoothRiemannianMetric I M) {k : ℕ}
    (φ : ι → DifferentialForm I M k) (w : ι → ℝ) (hφ : JetPolyBounded g φ w) (a : ι → ℝ → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hab : CoeffRapid a w univ) (p : M × ℝ) :
    modeSeriesForm g φ w hφ a ha hab p = ∑' i, a i p.2 • Collar.lift (φ i) p := rfl

theorem hasSum_modeSeriesForm (g : SmoothRiemannianMetric I M) {k : ℕ}
    (φ : ι → DifferentialForm I M k) (w : ι → ℝ) (hφ : JetPolyBounded g φ w) (a : ι → ℝ → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hab : CoeffRapid a w univ) (p : M × ℝ) :
    HasSum (fun i => a i p.2 • Collar.lift (φ i) p) (modeSeriesForm g φ w hφ a ha hab p) :=
  hasSum_modeSeries g hφ isOpen_univ (fun i => (ha i).contDiffOn) hab (mem_univ p.2)

/-- **Slices of the mode series:** `W|_{u = s} = Σᵢ aᵢ(s) φᵢ` pointwise. -/
theorem hasSum_slice_modeSeriesForm (g : SmoothRiemannianMetric I M) {k : ℕ}
    (φ : ι → DifferentialForm I M k) (w : ι → ℝ) (hφ : JetPolyBounded g φ w) (a : ι → ℝ → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hab : CoeffRapid a w univ) (s : ℝ) (y : M) :
    HasSum (fun i => a i s • φ i y) (Collar.slice s (modeSeriesForm g φ w hφ a ha hab) y) := by
  let Λ := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin k) (F := ℝ)
    (mfderiv I (I.prod 𝓘(ℝ, ℝ)) (fun y : M => (y, s)) y)
  have h := (hasSum_modeSeriesForm g φ w hφ a ha hab (y, s)).mapL Λ
  have hslice : Collar.slice s (modeSeriesForm g φ w hφ a ha hab) y =
      Λ (modeSeriesForm g φ w hφ a ha hab (y, s)) := rfl
  rw [hslice]
  convert h using 1
  funext i
  rw [map_smul]
  congr 1
  exact (congrArg (fun β : DifferentialForm I M k => β y) (Collar.slice_lift s (φ i))).symm

/-- The normal part of a mode series of lifted forms vanishes. -/
theorem normal_modeSeriesForm (g : SmoothRiemannianMetric I M) {k : ℕ}
    (φ : ι → DifferentialForm I M (k + 1)) (w : ι → ℝ) (hφ : JetPolyBounded g φ w)
    (a : ι → ℝ → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hab : CoeffRapid a w univ) :
    Collar.normal (modeSeriesForm g φ w hφ a ha hab) = 0 := by
  apply ContMDiffSection.ext
  intro p
  ext v
  rw [Collar.normal_apply]
  change (modeSeriesForm g φ w hφ a ha hab p) (Matrix.vecCons ((0 : E), (1 : ℝ)) v) = 0
  have h := (hasSum_modeSeriesForm g φ w hφ a ha hab p).mapL
    (ContinuousAlternatingMap.apply ℝ _ ℝ (Matrix.vecCons ((0 : E), (1 : ℝ)) v))
  refine h.unique ?_
  convert hasSum_zero with i
  change (a i p.2 • Collar.lift (φ i) p) (Matrix.vecCons ((0 : E), (1 : ℝ)) v) = 0
  rw [ContinuousAlternatingMap.smul_apply]
  simp only [Collar.lift, DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [ContinuousAlternatingMap.map_coord_zero _ 0, smul_zero]
  have hf : ∀ z : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p,
      mfderiv (I.prod 𝓘(ℝ, ℝ)) I Prod.fst p z = z.1 := fun z => by
    rw [mfderiv_fst]
    rfl
  exact hf _

end Global

/-! ### Exponential coefficients -/

section Coefficients

variable {ι : Type*}

/-- **Exponential coefficients are rapid** on `U` as soon as
`Σᵢ |cᵢ| (1 + |λᵢ|)^N e^{-λᵢ u}` converges at every point of `U`. -/
theorem coeffRapid_exp (c lam : ι → ℝ) {U : Set ℝ}
    (hc : ∀ N : ℕ, ∀ u ∈ U,
      Summable (fun i => |c i| * (1 + |lam i|) ^ N * Real.exp (-(lam i) * u))) :
    CoeffRapid (fun i u => c i * Real.exp (-(lam i) * u)) lam U := by
  intro m N L hL hLU
  rcases L.eq_empty_or_nonempty with hL0 | hLne
  · exact ⟨0, by simp, fun i u hu => by simp [hL0] at hu⟩
  obtain ⟨u₁, hu₁, hmin⟩ := hL.exists_isLeast hLne
  obtain ⟨u₂, hu₂, hmax⟩ := hL.exists_isGreatest hLne
  refine ⟨fun i => |c i| * (1 + |lam i|) ^ m *
    (Real.exp (-(lam i) * u₁) + Real.exp (-(lam i) * u₂)), ?_, fun i u hu => ?_⟩
  · have h := ((hc (m + N) u₁ (hLU hu₁)).add (hc (m + N) u₂ (hLU hu₂)))
    refine h.congr fun i => ?_
    rw [pow_add]
    ring
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field,
      iteratedDeriv_exp_const_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _), abs_neg]
    have hl : |lam i| ^ m ≤ (1 + |lam i|) ^ m :=
      pow_le_pow_left₀ (abs_nonneg _) (by linarith) m
    have he : Real.exp (-(lam i) * u) ≤
        Real.exp (-(lam i) * u₁) + Real.exp (-(lam i) * u₂) := by
      have h1 := hmin hu
      have h2 := hmax hu
      rcases le_total 0 (lam i) with h0 | h0
      · have : Real.exp (-(lam i) * u) ≤ Real.exp (-(lam i) * u₁) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith [Real.exp_pos (-(lam i) * u₂)]
      · have : Real.exp (-(lam i) * u) ≤ Real.exp (-(lam i) * u₂) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith [Real.exp_pos (-(lam i) * u₁)]
    calc |c i| * (|lam i| ^ m * Real.exp (-(lam i) * u))
        ≤ |c i| * ((1 + |lam i|) ^ m *
          (Real.exp (-(lam i) * u₁) + Real.exp (-(lam i) * u₂))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hl he (Real.exp_pos _).le (by positivity))
            (abs_nonneg _)
      _ = _ := by ring

theorem contDiff_exp_coeff (c lam : ℝ) : ContDiff ℝ ∞ (fun u : ℝ => c * Real.exp (-lam * u)) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

end Coefficients

end ModeSeries

end IndexTheory

end
