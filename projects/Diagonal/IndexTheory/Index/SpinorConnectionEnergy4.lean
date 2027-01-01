import IndexTheory.Index.SpinorGreen4
import IndexTheory.Index.SpinCBundleConnectionLaplacian4
import IndexTheory.Index.SpinorVariationGreen4

/-! Integrated covariant energy for actual Hermitian bundle connections.
The negative Hessian trace is paired with the unaveraged sum of four squared
covariant derivatives. Separate integrability and coframe independence are proved;
this module supplies neither the H1 norm comparison nor weak elliptic regularity. -/

noncomputable section
open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.Spin4.ConnectionEnergy4
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open BundleConnectionLaplacian4
local notation "E4" => EuclideanSpace ℝ (Fin 4)

section General
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] 
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, NormedSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [HermitianSectionL2.UnitaryAtlas F V]
  (D : CovariantDerivative I F V)
  (g : SmoothRiemannianMetric I M)

omit [IsManifold I ∞ M]  [∀ x, IsScalarTower ℝ ℂ (V x)] in
private theorem contMDiffAt_inner {s t : ∀ y, V y} {x : M}
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ,F)) ∞ (fun y => (⟨y,s y⟩ : TotalSpace F V)) x)
    (ht : ContMDiffAt I (I.prod 𝓘(ℝ,F)) ∞ (fun y => (⟨y,t y⟩ : TotalSpace F V)) x) :
    ContMDiffAt I 𝓘(ℝ,ℂ) ∞ (fun y => inner ℂ (s y) (t y)) x := by
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have hsc := (e.contMDiffAt_section_iff hx).mp hs
  have htc := (e.contMDiffAt_section_iff hx).mp ht
  apply ((contDiff_inner (𝕜 := ℂ) (n := ∞)).contMDiff.contMDiffAt.comp x
    (hsc.prodMk_space htc)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact (HermitianSectionL2.UnitaryAtlas.inner_trivializationAt x y hy (s y) (t y)).symm

def covariantPairingCovector (s t : ∀ y, V y) (x : M) : TangentSpace I x →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp
    (((innerSL ℂ (t x)).restrictScalars ℝ).comp (D s x))

omit [IsManifold I ∞ M] [InnerProductSpace ℂ F] 
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] [HermitianSectionL2.UnitaryAtlas F V] in
theorem covariantPairingCovector_apply (s t : ∀ y, V y) (x : M) (X : TangentSpace I x) :
    covariantPairingCovector D s t x X = inner ℂ (D s x X) (t x) :=
  inner_conj_symm _ _

def covariantPairingCurrent (L : ℂ →L[ℝ] ℝ) (s t : ∀ y, V y) (x : M) : TangentSpace I x :=
  metricCovectorSharp g x (L.comp (covariantPairingCovector D s t x))

omit [InnerProductSpace ℂ F]  [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [HermitianSectionL2.UnitaryAtlas F V] in
theorem covariantPairingCurrent_inner (L : ℂ →L[ℝ] ℝ) (s t : ∀ y, V y)
    (x : M) (X : TangentSpace I x) :
    g.inner x (covariantPairingCurrent D g L s t x) X = L (inner ℂ (D s x X) (t x)) := by
  rw [covariantPairingCurrent, metricCovectorSharp_inner]
  exact congrArg L (covariantPairingCovector_apply D s t x X)

omit [InnerProductSpace ℂ F]  [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [HermitianSectionL2.UnitaryAtlas F V] in
theorem covariantPairingCurrent_coframe (L : ℂ →L[ℝ] ℝ) (s t : ∀ y, V y)
    (x : M) (q : MetricTangentCoframe g x) :
    covariantPairingCurrent D g L s t x = ∑ a : Fin 4,
      L (inner ℂ (D s x ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))
        (t x)) • (q.toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1) := by
  have h := congrArg (q.toContinuousLinearEquiv g).symm
    ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr
      (q.toContinuousLinearEquiv g (covariantPairingCurrent D g L s t x)))
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, covariantPairingCurrent, metricCovectorSharp_coframe,
    ContinuousLinearMap.comp_apply, covariantPairingCovector_apply] using h.symm

variable (hD : D.ContMDiffCovariantDerivative ∞)
  {ι : Type*} (C : SpinCCocycle4 I M ι)
  (q : ι → ∀ y : M, MetricTangentCoframe g y)
  (hframe : ∀ i, ∀ a : Fin 4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)⟩ :
      TangentBundle I M)) (C.baseSet i))

include hD in
omit [InnerProductSpace ℂ F]  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [ContMDiffVectorBundle ∞ F V I] [HermitianSectionL2.UnitaryAtlas F V]
  [∀ x, InnerProductSpace ℂ (V x)] in
private theorem contMDiff_covariant (s : ContMDiffSection I F ∞ V) :
    ContMDiff I (I.prod 𝓘(ℝ, E4 →L[ℝ] F)) ∞
      (fun y => (⟨y, D s y⟩ : TotalSpace (E4 →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) := by
  exact contMDiffOn_univ.mp (hD.contMDiff.contMDiff (by simpa using s.contMDiff.contMDiffOn))

include hD hframe in
theorem contMDiff_covariantPairingCurrent (L : ℂ →L[ℝ] ℝ)
    (s t : ContMDiffSection I F ∞ V) :
    ContMDiff I I.tangent ∞
      (fun y => (⟨y, covariantPairingCurrent D g L s t y⟩ : TangentBundle I M)) := by
  intro x
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  have hnhds := (C.isOpen_baseSet i).mem_nhds hx
  have hsum : ContMDiffAt I I.tangent ∞ (fun y =>
      (⟨y, ∑ a : Fin 4,
        L (inner ℂ (D s y (((q i y).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single a 1))) (t y)) •
        ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)⟩ :
          TangentBundle I M)) x := by
    apply ContMDiffAt.sum_section
    intro a _
    have hY := (hframe i a).contMDiffAt hnhds
    have hd := ((contMDiff_covariant D hD s) x).clm_bundle_apply hY
    exact (L.contMDiff.contMDiffAt.comp x (contMDiffAt_inner hd t.contMDiff.contMDiffAt)).smul_section hY
  apply hsum.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y =>
    congrArg (TotalSpace.mk y) (covariantPairingCurrent_coframe D g L s t y (q i y))

def covariantPairingCurrentSection (L : ℂ →L[ℝ] ℝ) (s t : ContMDiffSection I F ∞ V) :
    ContMDiffSection I E4 ∞ (TangentSpace I : M → Type _) :=
  ⟨covariantPairingCurrent D g L s t,
    contMDiff_covariantPairingCurrent D g hD C q hframe L s t⟩

/-- The positive, unaveraged metric contraction of the two actual derivatives. -/
def covariantEnergy (s t : ∀ y, V y) (x : M) : ℂ :=
  ∑ a : Fin 4, inner ℂ
    (D s x (((defaultMetricTangentCoframe g x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single a 1)))
    (D t x (((defaultMetricTangentCoframe g x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single a 1)))

omit [InnerProductSpace ℂ F]  [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [HermitianSectionL2.UnitaryAtlas F V] in
theorem covariantEnergy_coframe (s t : ∀ y, V y) (x : M) (p : MetricTangentCoframe g x) :
    covariantEnergy D g s t x = ∑ a : Fin 4, inner ℂ
      (D s x ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))
      (D t x ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
    LinearMap.mk₂ ℝ (fun X Y => inner ℂ (D s x X) (D t x Y))
      (by intros; simp only [map_add, inner_add_left])
      (by intros; simp only [map_smul, inner_smul_left_eq_smul])
      (by intros; simp only [map_add, inner_add_right])
      (by intros; simp only [map_smul, inner_smul_right_eq_smul])
  have h := ((EuclideanSpace.basisFun (Fin 4) ℝ).map
      (defaultMetricTangentCoframe g x).symm).sum_bilinear_diag_eq
    ((EuclideanSpace.basisFun (Fin 4) ℝ).map p.symm) B
  have hd (v : E4) : (defaultMetricTangentCoframe g x).symm v =
      ((defaultMetricTangentCoframe g x).toContinuousLinearEquiv g).symm v := rfl
  have hp (v : E4) : p.symm v = (p.toContinuousLinearEquiv g).symm v := rfl
  simpa only [covariantEnergy, B, OrthonormalBasis.map_apply, hd, hp,
    EuclideanSpace.basisFun_apply, LinearMap.mk₂_apply] using h

include hD hframe in
theorem contMDiff_covariantEnergy (s t : ContMDiffSection I F ∞ V) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (covariantEnergy D g s t) := by
  intro x
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  have hnhds := (C.isOpen_baseSet i).mem_nhds hx
  have hsum : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => ∑ a : Fin 4,
      inner ℂ (D s y (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))
        (D t y (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))) x := by
    apply ContMDiffAt.sum
    intro a _
    have hY := (hframe i a).contMDiffAt hnhds
    exact contMDiffAt_inner
      ((contMDiff_covariant D hD s).contMDiffAt.clm_bundle_apply hY)
      ((contMDiff_covariant D hD t).contMDiffAt.clm_bundle_apply hY)
  apply hsum.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y => covariantEnergy_coframe D g s t y (q i y)

variable [T2Space M] [BoundarylessManifold I M]
  (hmetric : ∀ {s t : ∀ y, V y} {x : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun y => (⟨y,s y⟩ : TotalSpace F V)) x →
    MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun y => (⟨y,t y⟩ : TotalSpace F V)) x →
    ∀ X : TangentSpace I x, mvfderiv I (fun y => inner ℂ (s y) (t y)) x X =
      inner ℂ (D s x X) (t x) + inner ℂ (s x) (D t x X))

include hD hframe hmetric in
theorem leviCivita_covariantPairingCurrent
    (L : ℂ →L[ℝ] ℝ) (s t : ContMDiffSection I F ∞ V)
    (Y : ∀ y : M, TangentSpace I y) (x : M)
    (hY : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x)
    (X : TangentSpace I x) :
    let J := covariantPairingCurrentSection D g hD C q hframe L s t
    g.inner x (LeviCivita g J x X) (Y x) =
      L (inner ℂ (D.hessian (LeviCivita g) s x X (Y x)) (t x) +
        inner ℂ (D s x (Y x)) (D t x X)) := by
  dsimp only
  let J := covariantPairingCurrentSection D g hD C q hframe L s t
  have hd := (contMDiff_covariant D hD s) x
  have hdY := hd.clm_bundle_apply hY
  have hf := contMDiffAt_inner hdY t.contMDiff.contMDiffAt
  have hm := LeviCivita_isMetricCompatible g
    (Y := J) (Z := Y) J.mdifferentiableAt (hY.mdifferentiableAt (by simp)) (mem_univ x) X
  change mvfderiv I (fun y => g.inner y (J y) (Y y)) x X =
    g.inner x (LeviCivita g J x X) (Y x) + g.inner x (J x) (LeviCivita g Y x X) at hm
  have he : (fun y => g.inner y (J y) (Y y)) =
      fun y => L (inner ℂ (D s y (Y y)) (t y)) :=
    funext fun y => covariantPairingCurrent_inner D g L s t y (Y y)
  rw [he, GreenSpinor4.mvfderiv_complex_clm L (hf.mdifferentiableAt (by simp)) X,
    hmetric (hdY.mdifferentiableAt (by simp)) t.mdifferentiableAt X] at hm
  have hj := covariantPairingCurrent_inner D g L s t x (LeviCivita g Y x X)
  change g.inner x (J x) (LeviCivita g Y x X) = _ at hj
  rw [hj] at hm
  rw [D.hessian_apply (LeviCivita g) (hd.mdifferentiableAt (by simp))
    (hY.mdifferentiableAt (by simp)) X, inner_sub_left]
  simp only [map_add, map_sub] at hm ⊢
  linarith

variable [SigmaCompactSpace M] [I.Boundaryless]
include hD hframe hmetric in
omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem divergence_covariantPairingCurrent
    (L : ℂ →L[ℝ] ℝ) (s t : ContMDiffSection I F ∞ V) (x : M) :
    let J := covariantPairingCurrentSection D g hD C q hframe L s t
    divergenceG g J x = L
      (-inner ℂ (Helpers.negativeMetricTrace g (D.hessian (LeviCivita g) s x)) (t x) +
        covariantEnergy D g s t x) := by
  dsimp only
  let J := covariantPairingCurrentSection D g hD C q hframe L s t
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let b : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).map (q i x).symm
  rw [divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g J
    BoundarylessManifold.isInteriorPoint, Geometry.Operator.divergence,
    ← LeviCivita_eq_leviCivitaConnectionOfMetric, LinearMap.trace_eq_sum_inner _ b,
    Helpers.negativeMetricTrace_eq g (EuclideanSpace.basisFun (Fin 4) ℝ) (q i x),
    inner_neg_left, neg_neg, sum_inner, covariantEnergy_coframe D g s t x (q i x),
    ← Finset.sum_add_distrib, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [b, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
  change g.inner x ((q i x).symm (EuclideanSpace.single a 1))
    (LeviCivita g J x ((q i x).symm (EuclideanSpace.single a 1))) = _
  rw [g.symm]
  exact leviCivita_covariantPairingCurrent D g hD C q hframe hmetric L s t
    (fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) x
    ((hframe i a).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx))
    ((q i x).symm (EuclideanSpace.single a 1))

include hD hframe hmetric in
omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem laplacianPairing_eq_energy_sub_divergence
    (s t : ContMDiffSection I F ∞ V) (x : M) :
    let JR := covariantPairingCurrentSection D g hD C q hframe Complex.reCLM s t
    let JI := covariantPairingCurrentSection D g hD C q hframe Complex.imCLM s t
    inner ℂ (Helpers.negativeMetricTrace g (D.hessian (LeviCivita g) s x)) (t x) =
      covariantEnergy D g s t x -
        ((divergenceG g JR x : ℝ) + Complex.I * (divergenceG g JI x : ℝ)) := by
  dsimp only
  have hr := divergence_covariantPairingCurrent D g hD C q hframe hmetric Complex.reCLM s t x
  have hi := divergence_covariantPairingCurrent D g hD C q hframe hmetric Complex.imCLM s t x
  dsimp only at hr hi
  simp only [map_add, map_neg, Complex.reCLM_apply, Complex.imCLM_apply] at hr hi
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
    linarith
  · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, zero_add]
    linarith

section Closed
variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include hD hframe hmetric in
theorem integrable_connectionEnergyPairings (s t : ContMDiffSection I F ∞ V) :
    Integrable (fun x => inner ℂ
      (Helpers.negativeMetricTrace g (D.hessian (LeviCivita g) s x)) (t x))
        (riemannianVolumeMeasure I M g) ∧
    Integrable (covariantEnergy D g s t) (riemannianVolumeMeasure I M g) := by
  let JR := covariantPairingCurrentSection D g hD C q hframe Complex.reCLM s t
  let JI := covariantPairingCurrentSection D g hD C q hframe Complex.imCLM s t
  have he := (contMDiff_covariantEnergy D g hD C q hframe s t).continuous
  have hr := (divergence_g_contMDiff g JR).continuous
  have hi := (divergence_g_contMDiff g JI).continuous
  constructor
  · have hc : Continuous (fun x => covariantEnergy D g s t x -
        ((divergenceG g JR x : ℝ) + Complex.I * (divergenceG g JI x : ℝ))) :=
      he.sub ((Complex.continuous_ofReal.comp hr).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hi)))
    have heq : (fun x => inner ℂ
        (Helpers.negativeMetricTrace g (D.hessian (LeviCivita g) s x)) (t x)) =
        fun x => covariantEnergy D g s t x -
          ((divergenceG g JR x : ℝ) + Complex.I * (divergenceG g JI x : ℝ)) :=
      funext fun x => laplacianPairing_eq_energy_sub_divergence D g hD C q hframe hmetric s t x
    rw [heq]
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hD hframe hmetric in
set_option backward.isDefEq.respectTransparency false in
theorem integral_connectionLaplacian_pairing (s t : ContMDiffSection I F ∞ V) :
    (∫ x, inner ℂ (Helpers.negativeMetricTrace g (D.hessian (LeviCivita g) s x)) (t x)
      ∂riemannianVolumeMeasure I M g) =
    ∫ x, covariantEnergy D g s t x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let f : M → ℂ := fun x =>
    -inner ℂ (Helpers.negativeMetricTrace g (D.hessian (LeviCivita g) s x)) (t x) +
      covariantEnergy D g s t x
  obtain ⟨hp, he⟩ := integrable_connectionEnergyPairings D g hD C q hframe hmetric s t
  have hf : Integrable f μ := hp.neg.add he
  have hL (L : ℂ →L[ℝ] ℝ) : L (∫ x, f x ∂μ) = 0 := by
    let J := covariantPairingCurrentSection D g hD C q hframe L s t
    calc
      L (∫ x, f x ∂μ) = ∫ x, L (f x) ∂μ := (L.integral_comp_comm hf).symm
      _ = ∫ x, divergenceG g J x ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          (divergence_covariantPairingCurrent D g hD C q hframe hmetric L s t x).symm
      _ = 0 := integral_divergence_eq_zero_of_compact g J
  have hz : (∫ x, f x ∂μ) = 0 := by
    apply Complex.ext
    · exact hL Complex.reCLM
    · exact hL Complex.imCLM
  change (∫ x, -inner ℂ (Helpers.negativeMetricTrace g (D.hessian (LeviCivita g) s x)) (t x) +
    covariantEnergy D g s t x ∂μ) = 0 at hz
  have hn : Integrable (fun x => -inner ℂ
      (Helpers.negativeMetricTrace g (D.hessian (LeviCivita g) s x)) (t x)) μ := hp.neg
  rw [integral_add hn he, integral_neg] at hz
  exact neg_add_eq_zero.mp hz

end Closed
omit [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] [I.Boundaryless]
  [InnerProductSpace ℂ F] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [HermitianSectionL2.UnitaryAtlas F V] in
theorem covariantEnergy_self (s : ∀ y, V y) (x : M) (p : MetricTangentCoframe g x) :
    covariantEnergy D g s s x = ((∑ a : Fin 4,
      ‖D s x ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))‖ ^ 2 : ℝ) : ℂ) := by
  rw [covariantEnergy_coframe D g s s x p]
  simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_sum, Complex.ofReal_pow]
  rfl

end General

section Chiral
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ y : M, MetricTangentCoframe g y)
  (R : SpinCFrameRegularity4 A g q)
private local instance positiveFiberScalarTower :
    ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)
private local instance negativeFiberScalarTower :
    ∀ x, IsScalarTower ℝ ℂ (C.negativeCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ negativeSpinors)
include R
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem integral_positiveConnectionLaplacian_pairing
    (s t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    (∫ x, inner ℂ (positiveConnectionLaplacian A g s x) (t x)
      ∂riemannianVolumeMeasure I M g) =
    ∫ x, covariantEnergy A.positiveCovariantDerivative g s t x
      ∂riemannianVolumeMeasure I M g := by
  exact integral_connectionLaplacian_pairing A.positiveCovariantDerivative g
    (BundleConnectionSmooth4.positiveCovariantDerivative_contMDiff A g q R) C q R.frame_smooth
    (fun hs ht X => A.positiveCovariantDerivative_metric hs ht X) s t

set_option backward.isDefEq.respectTransparency false in
theorem integral_negativeConnectionLaplacian_pairing
    (s t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    (∫ x, inner ℂ (negativeConnectionLaplacian A g s x) (t x)
      ∂riemannianVolumeMeasure I M g) =
    ∫ x, covariantEnergy A.negativeCovariantDerivative g s t x
      ∂riemannianVolumeMeasure I M g := by
  exact integral_connectionLaplacian_pairing A.negativeCovariantDerivative g
    (BundleConnectionSmooth4.negativeCovariantDerivative_contMDiff A g q R) C q R.frame_smooth
    (fun hs ht X => A.negativeCovariantDerivative_metric hs ht X) s t

set_option backward.isDefEq.respectTransparency false in
theorem integral_positiveConnectionLaplacian_self
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    (∫ x, inner ℂ (positiveConnectionLaplacian A g s x) (s x)
      ∂riemannianVolumeMeasure I M g) =
    ∫ x, ((∑ a : Fin 4, ‖A.positiveCovariantDerivative s x
      (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single a 1))‖ ^ 2 : ℝ) : ℂ)
      ∂riemannianVolumeMeasure I M g := by
  rw [integral_positiveConnectionLaplacian_pairing A g q R]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    covariantEnergy_self A.positiveCovariantDerivative g s x (q (C.indexAt x) x)

set_option backward.isDefEq.respectTransparency false in
theorem integral_negativeConnectionLaplacian_self
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    (∫ x, inner ℂ (negativeConnectionLaplacian A g s x) (s x)
      ∂riemannianVolumeMeasure I M g) =
    ∫ x, ((∑ a : Fin 4, ‖A.negativeCovariantDerivative s x
      (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single a 1))‖ ^ 2 : ℝ) : ℂ)
      ∂riemannianVolumeMeasure I M g := by
  rw [integral_negativeConnectionLaplacian_pairing A g q R]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    covariantEnergy_self A.negativeCovariantDerivative g s x (q (C.indexAt x) x)

end Chiral
end IndexTheory.Index.Spin4.ConnectionEnergy4
