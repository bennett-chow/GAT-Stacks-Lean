import IndexTheory.Index.HermitianSectionChartL2
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Closedness
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.WeakDerivatives
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Faithful Hilbert H1 completion of the original smooth Hermitian sections

A supplied finite smooth partition of unity is subordinate to actual base
charts and unitary bundle charts. Its cutoff coordinates and their actual
first Euclidean derivatives define a Hilbert graph norm on the ORIGINAL
smooth sections, together with their existing global L2 norm. The closed
graph image is complete and has dense original smooth image.

The bounded projection to the ORIGINAL global L2 completion is proved
injective using actual scalar weak-derivative closability, finite real fiber
coordinates, and the proved uniform cutoff-chart L2 comparison. Injectivity
is not a hypothesis or a consequence of density alone.

Existence of the supplied finite partition, equivalence with other H1
norms, compactness of this inclusion, and boundedness of the Dirac operator
are separate obligations, not conclusions of this module.
-/

noncomputable section
namespace IndexTheory.Index.HermitianSectionH1
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal

section LinearTesting
variable {X F G : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure X}

theorem clm_memLp (L : F →L[ℝ] G) {u : X → F} (hu : MemLp u 2 μ) :
    MemLp (fun x => L (u x)) 2 μ :=
  hu.of_le_mul (L.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall (fun x => L.le_opNorm (u x)))

theorem clm_eLpNorm_tendsto_zero (L : F →L[ℝ] G) {u : ℕ → X → F}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (h0 : Tendsto (fun n => eLpNorm (u n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => L (u n x)) 2 μ) atTop (𝓝 0) := by
  have hbound (n : ℕ) : eLpNorm (fun x => L (u n x)) 2 μ ≤
      ENNReal.ofReal ‖L‖ * eLpNorm (u n) 2 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (L.continuous.comp_aestronglyMeasurable (hu n))
      (Eventually.of_forall (fun x => L.le_opNorm (u n x))) 2
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖L‖) h0
    (Or.inr (by simp))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ht) (fun _ => bot_le) hbound

end LinearTesting

/-- If smooth scalar functions tend to zero in L2 and one actual partial
derivative tends to a measurable L2 function, that limit vanishes a.e. -/
private theorem scalar_partial_derivative_closable_l2
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (i : Fin d) {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ n, ContDiff ℝ 1 (u n))
    (huL2 : ∀ n, MemLp (u n) 2 (volume.restrict Ω))
    (hduL2 : ∀ n, MemLp (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1))
      2 (volume.restrict Ω))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : MemLp v 2 (volume.restrict Ω))
    (hu0 : Tendsto (fun n => eLpNorm (u n) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (hduv : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1) - v x)
        2 (volume.restrict Ω)) atTop (𝓝 0)) :
    v =ᵐ[volume.restrict Ω] 0 := by
  have hweak := DifferentialGeometry.Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_of_tendsto_eLpNorm
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) i huL2 hduL2
    (MemLp.zero : MemLp (0 : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict Ω)) hv
    (fun n => DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ (hu n))
    (by simpa using hu0) hduv
  have hz : DeGiorgi.HasWeakPartialDeriv i (0 : EuclideanSpace ℝ (Fin d) → ℝ)
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) Ω := by
    intro φ _ _ _
    simp
  exact hweak.ae_eq hΩ hz (hv.locallyIntegrable (by norm_num))
    locallyIntegrable_zero


/-- Actual vector-valued first derivatives are closable in L2. A finite
real coordinate basis applies the proved scalar weak-derivative theorem.
This includes complex finite-dimensional fibers by restriction to real scalars. -/
theorem partial_derivative_closable_l2
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (i : Fin d) {u : ℕ → EuclideanSpace ℝ (Fin d) → F}
    (hu : ∀ n, ContDiff ℝ 1 (u n))
    (huL2 : ∀ n, MemLp (u n) 2 (volume.restrict Ω))
    (hduL2 : ∀ n, MemLp (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1))
      2 (volume.restrict Ω))
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : MemLp v 2 (volume.restrict Ω))
    (hu0 : Tendsto (fun n => eLpNorm (u n) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (hduv : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1) - v x)
        2 (volume.restrict Ω)) atTop (𝓝 0)) :
    v =ᵐ[volume.restrict Ω] 0 := by
  let b := Module.finBasis ℝ F
  let L (j : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ := (b.coord j).toContinuousLinearMap
  have hd (j : Fin (Module.finrank ℝ F)) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y => L j (u n y)) x (EuclideanSpace.single i 1) =
        L j (fderiv ℝ (u n) x (EuclideanSpace.single i 1)) := by
    have hh := ((L j).hasFDerivAt.comp x ((hu n).differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv
    exact congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) hh
  have hcoord (j : Fin (Module.finrank ℝ F)) :
      (fun x => L j (v x)) =ᵐ[volume.restrict Ω] 0 := by
    apply scalar_partial_derivative_closable_l2 hΩ i
      (fun n => (L j).contDiff.comp (hu n)) (fun n => clm_memLp (L j) (huL2 n))
      (fun n => by simpa only [Function.comp_def, hd] using clm_memLp (L j) (hduL2 n))
      (clm_memLp (L j) hv)
      (clm_eLpNorm_tendsto_zero (L j) (fun n => (huL2 n).aestronglyMeasurable) hu0)
    simpa only [Function.comp_def, Pi.sub_apply, hd, map_sub] using
      clm_eLpNorm_tendsto_zero (L j)
        (fun n => ((hduL2 n).sub hv).aestronglyMeasurable) hduv
  have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ j, L j (v x) = 0 :=
    ae_all_iff.mpr hcoord
  filter_upwards [hall] with x hx
  change v x = 0
  apply b.ext_elem
  intro j
  have hj := hx j
  change b.repr (v x) j = 0 at hj
  simpa only [map_zero, Finsupp.zero_apply] using hj


/-- Closability stated directly in the actual ordinary L2 carriers. -/
theorem partial_derivative_closable_toLp
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (i : Fin d) {u : ℕ → EuclideanSpace ℝ (Fin d) → F}
    (hu : ∀ n, ContDiff ℝ 1 (u n))
    (huL2 : ∀ n, MemLp (u n) 2 (volume.restrict Ω))
    (hduL2 : ∀ n, MemLp (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1))
      2 (volume.restrict Ω))
    {v : Lp F 2 (volume.restrict Ω)}
    (hu0 : Tendsto (fun n => (huL2 n).toLp (u n)) atTop (𝓝 0))
    (hduv : Tendsto (fun n => (hduL2 n).toLp
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1))) atTop (𝓝 v)) :
    v = 0 := by
  have hu0' : Tendsto (fun n => eLpNorm (u n) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u huL2
      (0 : EuclideanSpace ℝ (Fin d) → F) MemLp.zero).mp (by simpa using hu0)
    simpa only [sub_zero] using h
  have hdv : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1) - v x)
      2 (volume.restrict Ω)) atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hduL2 v (Lp.memLp v)).mp
    simpa only [Lp.toLp_coeFn] using hduv
  apply Lp.ext
  have hz := partial_derivative_closable_l2 hΩ i hu huL2 hduL2 (Lp.memLp v) hu0' hdv
  exact hz.trans (Lp.coeFn_zero F 2 (volume.restrict Ω)).symm




theorem partial_derivative_closable_toLp_volume
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (i : Fin d) :
    ∀ {u : ℕ → EuclideanSpace ℝ (Fin d) → F},
      (∀ n, ContDiff ℝ 1 (u n)) →
      (huL2 : ∀ n, MemLp (u n) 2 volume) →
      (hduL2 : ∀ n, MemLp (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1)) 2 volume) →
      ∀ {v : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
        Tendsto (fun n => (huL2 n).toLp (u n)) atTop (𝓝 0) →
        Tendsto (fun n => (hduL2 n).toLp
          (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1))) atTop (𝓝 v) → v = 0 := by
  intro u hu huL2 hduL2 v hu0 hduv
  have hu0' : Tendsto (fun n => eLpNorm (u n) 2 volume) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u huL2
      (0 : EuclideanSpace ℝ (Fin d) → F) MemLp.zero).mp (by simpa using hu0)
    simpa only [sub_zero] using h
  have hdv : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1) - v x)
      2 volume) atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hduL2 v (Lp.memLp v)).mp
    simpa only [Lp.toLp_coeFn] using hduv
  have hz : v =ᵐ[volume] 0 := by
    have h := partial_derivative_closable_l2 (Ω := Set.univ) isOpen_univ i hu
      (by simpa only [Measure.restrict_univ] using huL2)
      (by simpa only [Measure.restrict_univ] using hduL2)
      (v := v) (by simpa only [Measure.restrict_univ] using Lp.memLp v)
      (by simpa only [Measure.restrict_univ] using hu0')
      (by simpa only [Measure.restrict_univ] using hdv)
    simpa only [Measure.restrict_univ] using h
  exact Lp.ext (hz.trans (Lp.coeFn_zero F 2 volume).symm)


section OriginalSections
open Bundle IndexTheory.Index HermitianSectionL2 IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The ACTUAL first derivative of the actual cutoff coordinates is complex
linear in the original smooth section. It is not bounded for the L2 norm. -/
def derivativeCoordinatesLinear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] (EuStd → F) where
  toFun s := fun y => fderiv ℝ (chartCoordinatesLinear I a b ρ s) y v
  map_add' s t := by
    ext y
    change fderiv ℝ (chartCoordinatesLinear I a b ρ (s + t)) y v =
      fderiv ℝ (chartCoordinatesLinear I a b ρ s) y v + fderiv ℝ (chartCoordinatesLinear I a b ρ t) y v
    rw [(chartCoordinatesLinear I a b ρ).map_add,
      fderiv_add ((chartCoordinates_contDiff I a b hρ hρa hρb s).differentiable (by simp)).differentiableAt
        ((chartCoordinates_contDiff I a b hρ hρa hρb t).differentiable (by simp)).differentiableAt]
    rfl
  map_smul' z s := by
    ext y
    change fderiv ℝ (chartCoordinatesLinear I a b ρ (z • s)) y v =
      z • fderiv ℝ (chartCoordinatesLinear I a b ρ s) y v
    rw [(chartCoordinatesLinear I a b ρ).map_smul,
      fderiv_const_smul ((chartCoordinates_contDiff I a b hρ hρa hρb s).differentiable (by simp)).differentiableAt z]
    rfl

def derivativeL2Linear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] Lp F 2 (volume : Measure EuStd) where
  toFun s := (chartCoordinates_fderiv_memLp I a b hρ hρa hρb s v).toLp
    (fun y => fderiv ℝ (chartCoordinatesLinear I a b ρ s) y v)
  map_add' s t := by
    apply Lp.ext
    filter_upwards [(chartCoordinates_fderiv_memLp I a b hρ hρa hρb (s+t) v).coeFn_toLp,
      (chartCoordinates_fderiv_memLp I a b hρ hρa hρb s v).coeFn_toLp,
      (chartCoordinates_fderiv_memLp I a b hρ hρa hρb t v).coeFn_toLp,
      Lp.coeFn_add ((chartCoordinates_fderiv_memLp I a b hρ hρa hρb s v).toLp _)
        ((chartCoordinates_fderiv_memLp I a b hρ hρa hρb t v).toLp _)] with y hst hs ht hadd
    rw [hadd, Pi.add_apply, hst, hs, ht]
    exact congrFun ((derivativeCoordinatesLinear I a b hρ hρa hρb v).map_add s t) y
  map_smul' z s := by
    apply Lp.ext
    filter_upwards [(chartCoordinates_fderiv_memLp I a b hρ hρa hρb (z • s) v).coeFn_toLp,
      (chartCoordinates_fderiv_memLp I a b hρ hρa hρb s v).coeFn_toLp,
      Lp.coeFn_smul z ((chartCoordinates_fderiv_memLp I a b hρ hρa hρb s v).toLp _)] with y hzs hs hsmul
    simp only [RingHom.id_apply]
    rw [hsmul, Pi.smul_apply, hzs, hs]
    exact congrFun ((derivativeCoordinatesLinear I a b hρ hρa hρb v).map_smul z s) y


section FiniteCharts
variable [T2Space M] [UnitaryAtlas F V] [SecondCountableTopology F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]

/-- Actual chart values and derivatives in the finite L2 Hilbert product. -/
abbrev ChartAmbient := PiLp 2 (fun _ : J × Option (Fin (Module.finrank ℝ E)) =>
  Lp F 2 (volume : Measure EuStd))

/-- The outer product also has its genuine L2 norm, not the usual max norm. -/
abbrev GraphAmbient := WithLp 2
  (L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) ×
    ChartAmbient (E := E) (F := F) (J := J))

variable (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

/-- The original smooth graph; the actual finite partition of unity is
geometric input, so the cutoffs cannot all vanish on a nonempty manifold. -/
def graphMap : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    GraphAmbient (J := J) (F := F) (V := V) I g :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((smoothEmbedding I (riemannianVolumeMeasure I M g)).toLinearMap.prod
      ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.pi fun j =>
        match j.2 with
        | none => smoothChartL2 I g (a j.1) (b j.1) (ρ j.1).contMDiff (ha j.1) (hb j.1)
        | some i => derivativeL2Linear I (a j.1) (b j.1) (ρ j.1).contMDiff
            (ha j.1) (hb j.1) (EuclideanSpace.single i 1))))

def h1Submodule : Submodule ℂ (GraphAmbient (J := J) (F := F) (V := V) I g) :=
  (graphMap I g ρ a b ha hb).range.topologicalClosure

/-- The actual completion of the finite-cutoff derivative graph, with its
inherited Hilbert norm. No projection faithfulness is assumed. -/
abbrev H1 := h1Submodule I g ρ a b ha hb

def smoothEmbeddingH1 : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    H1 I g ρ a b ha hb :=
  (graphMap I g ρ a b ha hb).codRestrict _ (fun s =>
    (graphMap I g ρ a b ha hb).range.le_topologicalClosure ⟨s, rfl⟩)

def inclusion : H1 I g ρ a b ha hb →L[ℂ]
    L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) :=
  (WithLp.fstL 2 ℂ _ _).comp
    (h1Submodule I g ρ a b ha hb).subtypeL

omit [SecondCountableTopology F] in
theorem inclusion_smoothEmbedding
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    inclusion I g ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb s) =
      smoothEmbedding I (riemannianVolumeMeasure I M g) s := rfl

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH1_injective : Function.Injective (smoothEmbeddingH1 (F := F) (V := V) I g ρ a b ha hb) := by
  intro s t h
  apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
  exact congrArg (inclusion I g ρ a b ha hb) h

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH1_norm_sq
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ^ 2 =
      ‖s‖ ^ 2 + ∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖ ^ 2 := by
  change ‖graphMap I g ρ a b ha hb s‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  change ‖smoothEmbedding I (riemannianVolumeMeasure I M g) s‖ ^ 2 + _ = _
  rw [(smoothEmbedding I (riemannianVolumeMeasure I M g)).norm_map]


instance h1Complete [CompleteSpace F] : CompleteSpace (H1 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H1 h1Submodule
  infer_instance

omit [SecondCountableTopology F] in
theorem exists_smooth_sequence (x : H1 (F := F) (V := V) I g ρ a b ha hb) :
    ∃ s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      Tendsto (fun n => graphMap I g ρ a b ha hb (s n)) atTop (𝓝 x.val) := by
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp x.property
  have he : ∀ n, ∃ s, graphMap I g ρ a b ha hb s = w n := hw
  choose s hs using he
  refine ⟨s, ?_⟩
  have heq : (fun n => graphMap I g ρ a b ha hb (s n)) = w := funext hs
  rw [heq]
  exact ht

omit [SecondCountableTopology F] in
theorem denseRange_smoothEmbeddingH1 :
    DenseRange (smoothEmbeddingH1 (F := F) (V := V) I g ρ a b ha hb) := by
  intro x
  obtain ⟨s, hs⟩ := exists_smooth_sequence I g ρ a b ha hb x
  have ht : Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hs
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => Set.mem_range_self (s n))

omit [SecondCountableTopology F] in
theorem inclusion_norm_le (x : H1 (F := F) (V := V) I g ρ a b ha hb) :
    ‖inclusion I g ρ a b ha hb x‖ ≤ ‖x‖ :=
  WithLp.norm_fst_le _ x.val

omit [SecondCountableTopology F] in
theorem denseRange_inclusion : DenseRange (inclusion (F := F) (V := V) I g ρ a b ha hb) := by
  apply (denseRange_smoothEmbedding (F := F) (V := V) I (riemannianVolumeMeasure I M g)).mono
  rintro y ⟨s, rfl⟩
  exact ⟨smoothEmbeddingH1 I g ρ a b ha hb s, rfl⟩



/-- The inclusion is faithful because actual cutoff derivatives are
closable, not because smooth sections are merely dense. -/
theorem inclusion_eq_zero [FiniteDimensional ℝ F]
    (x : H1 (F := F) (V := V) I g ρ a b ha hb)
    (hx : inclusion I g ρ a b ha hb x = 0) : x = 0 := by
  obtain ⟨s, hs⟩ := exists_smooth_sequence I g ρ a b ha hb x
  have hglobal : Tendsto (fun n => smoothEmbedding I (riemannianVolumeMeasure I M g) (s n))
      atTop (𝓝 0) := by
    have ht := ((WithLp.fstL 2 ℂ
      (L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
      (ChartAmbient (E := E) (F := F) (J := J))).continuous.tendsto x.val).comp hs
    change Tendsto _ atTop (𝓝 (inclusion I g ρ a b ha hb x)) at ht
    rw [hx] at ht
    exact ht
  have hvalues (j : J) : Tendsto
      (fun n => smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (s n))
      atTop (𝓝 0) := by
    have ht := ((chartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)).continuous.tendsto 0).comp hglobal
    simpa only [Function.comp_def, chartL2_smoothEmbedding, map_zero] using ht
  have hcoords (j : J × Option (Fin (Module.finrank ℝ E))) : Tendsto
      (fun n => (graphMap I g ρ a b ha hb (s n)).snd j) atTop (𝓝 (x.val.snd j)) :=
    (((PiLp.proj 2 (fun _ : J × Option (Fin (Module.finrank ℝ E)) =>
      Lp F 2 (volume : Measure EuStd)) j).comp (WithLp.sndL 2 ℂ _ _)).continuous.tendsto x.val).comp hs
  have hvalue0 (j : J) : x.val.snd (j, none) = 0 :=
    tendsto_nhds_unique (hcoords (j, none)) (hvalues j)
  have hderiv0 (j : J) (i : Fin (Module.finrank ℝ E)) : x.val.snd (j, some i) = 0 := by
    apply partial_derivative_closable_toLp_volume i
      (u := fun n => chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ (s n)))
      (fun n => (chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n))).of_le (by simp))
      (fun n => chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)))
      (fun n => chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1))
    · exact hvalues j
    · exact hcoords (j, some i)
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact hx
  · apply (WithLp.equiv 2 _).injective
    funext j
    rcases j with ⟨j, idx⟩
    cases idx with
    | none => exact hvalue0 j
    | some i => exact hderiv0 j i

theorem inclusion_injective [FiniteDimensional ℝ F] :
    Function.Injective (inclusion (F := F) (V := V) I g ρ a b ha hb) := by
  intro x y h
  have hz : inclusion I g ρ a b ha hb (x-y) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (inclusion_eq_zero I g ρ a b ha hb (x-y) hz)


end FiniteCharts

end OriginalSections

end IndexTheory.Index.HermitianSectionH1
