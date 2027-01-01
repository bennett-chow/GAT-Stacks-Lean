/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePatchMetric
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # Exact transfer of the energy and graph integrals -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

variable {ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {l : ℝ} {x : M}

/-- Equality of integrals with a separate check for integrability. -/
def nativeIntegralMatch {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) (ν : Measure Z) (a : Y → ℝ) (b : Z → ℝ) : Prop :=
  (Integrable a μ ↔ Integrable b ν) ∧ (∫ y, a y ∂μ) = ∫ z, b z ∂ν

/-- Both physical errors are transferred without a multiplicative loss.
Only smoothness on the open side is required. -/
def nativePatchIntegralContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (P : NativeSublevelPatch ρ l x) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin P.n)
  letI : MeasurableSpace X := borel X
  let H := {z : X | 0 < z.1}
  RegularLevel (E := E) ρ l →
    ∀ h U, nativePatchMetricMatch g P h U →
    ∀ (f : M → ℝ) (F : X → ℝ), tsupport f ⊆ U → tsupport F ⊆ P.coord '' U →
      (∀ y, ρ y < l → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ f y) → ContDiffOn ℝ ∞ F H →
      EqOn f (F ∘ P.coord) U →
      let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l)
      let ν := (riemannianVolumeMeasure 𝓘(ℝ, X) X h).restrict H
      let A := fun y => f y ^ 2 + normGradSqFun g f y
      let B := fun z => F z ^ 2 + normGradSqFun h F z
      nativeIntegralMatch μ ν A B ∧
        nativeIntegralMatch μ ν (nativeGraphSquare g f)
          (fun z => B z + laplacian (LeviCivita h) h F z ^ 2)

/-- The remaining approximation problem on one half-space. All approximation
norms are for the same smooth metric. Only the first-order trials are interior. -/
def nativeInwardGraphDensity (n : ℕ) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  letI : MeasurableSpace X := borel X
  let H := {z : X | 0 < z.1}
  ∀ h : SmoothRiemannianMetric 𝓘(ℝ, X) X,
    let ν := (riemannianVolumeMeasure 𝓘(ℝ, X) X h).restrict H
    let T := fun (w : X → ℝ) z => w z ^ 2 + normGradSqFun h w z
    let G := fun (w : X → ℝ) z => T w z + laplacian (LeviCivita h) h w z ^ 2
    ∀ O L : Set X, IsOpen O → IsCompact L → L ⊆ O →
    ∀ F : X → ℝ, tsupport F ⊆ L → ContDiffOn ℝ ∞ F H → (∀ z ∉ H, F z = 0) →
      Integrable (G F) ν →
      (∃ v : ℕ → X → ℝ, (∀ j, ContDiff ℝ ∞ (v j) ∧ tsupport (v j) ⊆ L ∩ H) ∧
        (∀ j, Integrable (T (F - v j)) ν) ∧
        Tendsto (fun j => ∫ z, T (F - v j) z ∂ν) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → ∃ w : X → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ O ∧ (∀ z, z.1 = 0 → w z = 0) ∧ Integrable (G (w - F)) ν ∧
        (∫ z, G (w - F) z ∂ν) ≤ ε

/-- From half-space approximation to the original compact regular level. -/
def nativeInwardGraphContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  (∀ n, nativeInwardGraphDensity n) →
    ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ), IsCompact (domain ρ l) →
      RegularLevel (E := E) ρ l → nativeSublevelLocalDensity g ρ l

private lemma supported_transfer {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} {S : Set Y} {O : Set Z} {ψ : Z → Y}
    (hm : μ.restrict S = Measure.map ψ (ν.restrict O)) (hp : AEMeasurable ψ (ν.restrict O))
    {a : Y → ℝ} {b : Z → ℝ} (ha : AEStronglyMeasurable a μ)
    (hs : ∀ y ∉ S, a y = 0) (ho : ∀ z ∉ O, b z = 0)
    (he : a ∘ ψ =ᵐ[ν.restrict O] b) : nativeIntegralMatch μ ν a b := by
  have hma := ha.mono_measure (Measure.restrict_le_self (s := S) (μ := μ))
  rw [hm] at hma
  have hsa : Function.support a ⊆ S :=
    fun y hy => Classical.byContradiction fun h => hy (hs y h)
  have hsb : Function.support b ⊆ O :=
    fun z hz => Classical.byContradiction fun h => hz (ho z h)
  constructor
  · rw [← integrableOn_iff_integrable_of_support_subset hsa,
      ← integrableOn_iff_integrable_of_support_subset hsb, IntegrableOn, IntegrableOn, hm,
      integrable_map_measure hma hp]
    exact integrable_congr he
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero ho, hm, integral_map hp hma]
  exact integral_congr_ae he

private lemma both_zero {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace Y] [ChartedSpace A Y]
    [IsManifold 𝓘(ℝ, A) ∞ Y] (g : SmoothRiemannianMetric 𝓘(ℝ, A) Y)
    {f : Y → ℝ} {y : Y} (hy : y ∉ tsupport f) :
    (f y ^ 2 + normGradSqFun g f y = 0) ∧
    (f y ^ 2 + normGradSqFun g f y + laplacian (LeviCivita g) g f y ^ 2 = 0) := by
  have he : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hy
  have hg := gradFun_eq_zero_of_eventuallyEq_zero g he
  have hd := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g he).1
  unfold normGradSqFun
  rw [image_eq_zero_of_notMem_tsupport hy, hg, hd]
  simp

open private graph_measurable from RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelDensity
open private extend_at extend_support from RicciFlow.Geometry.Flow.RicciFlow.NativePatchTransport

private lemma domain_volume (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hr : RegularLevel (E := E) ρ l) :
    (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (nativeStrictSublevel ρ l) :=
  (native_sublevel_volume g ρ l hr).2.symm.trans
    (map_riemannianVolumeMeasure_restrictOpen g (nativeStrictSublevel ρ l))

/-- Both integrated errors on the physical closed domain agree with the
corresponding inward integrals, including the integrability conditions. -/
theorem native_patch_integral (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (P : NativeSublevelPatch ρ l x) : nativePatchIntegralContract g P := by
  unfold nativePatchIntegralContract
  intro X H hr h U hm f F hs ht hf hF he μ ν A B
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let W := nativeStrictSublevel ρ l
  let O := P.coord '' U
  let ψ : X → M := P.coord.symm
  obtain ⟨hu, _, hu', ho, _, hv, hj⟩ := hm
  have hh : IsOpen H := isOpen_lt continuous_const continuous_fst
  have hside (y : M) (hy : y ∈ U) : P.coord y ∈ H ↔ y ∈ W := by
    change 0 < (P.coord y).1 ↔ ρ y < l
    rw [P.height y (hu' hy), sub_pos]
  have him : P.coord '' (U ∩ (W : Set M)) = O ∩ H := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hw⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hy, (hside y hy).mpr hw⟩
    rintro ⟨⟨y, hy, rfl⟩, hz⟩
    exact ⟨y, ⟨hy, (hside y hy).mp hz⟩, rfl⟩
  have hm' : μ.restrict U = Measure.map ψ (ν.restrict O) := by
    unfold μ ν
    rw [domain_volume g hr, Measure.restrict_restrict hu.measurableSet,
      Measure.restrict_restrict ho.measurableSet, hv _ (hu.inter W.isOpen) inter_subset_left,
      him]
  have hp : AEMeasurable ψ (ν.restrict O) := by
    apply ContinuousOn.aemeasurable _ ho.measurableSet
    apply P.coord.symm.contMDiffOn.continuousOn.mono
    rintro _ ⟨y, hy, rfl⟩
    exact P.coord.map_source (hu' hy)
  have he' : ∀ᵐ z ∂ν.restrict O, A (ψ z) = B z ∧
      laplacian (LeviCivita g) g f (ψ z) = laplacian (LeviCivita h) h F z := by
    filter_upwards [ae_restrict_mem ho.measurableSet,
      ae_restrict_of_ae (ae_restrict_mem (μ := riemannianVolumeMeasure 𝓘(ℝ, X) X h)
        hh.measurableSet)] with z hz hz'
    obtain ⟨y, hy, rfl⟩ := hz
    have hi : ψ (P.coord y) = y := P.coord.left_inv (hu' hy)
    rw [hi]
    obtain ⟨h₀, h₁, h₂⟩ := hj y hy f F (hF.contDiffAt (hh.mem_nhds hz'))
      (eventuallyEq_of_mem (hu.mem_nhds hy) (fun _ hy' => he hy'))
    exact ⟨congrArg₂ (· + ·) (congrArg (· ^ 2) h₀) h₁, h₂⟩
  obtain ⟨ha, hb⟩ := graph_measurable g ρ l hr f hf
  have h₁ (y : M) (hy : y ∉ U) := both_zero g (f := f) (fun h => hy (hs h))
  have h₂ (z : X) (hz : z ∉ O) := both_zero h (f := F) (fun h => hz (ht h))
  refine ⟨supported_transfer hm' hp ha (fun y hy => (h₁ y hy).1) (fun z hz => (h₂ z hz).1)
    (he'.mono fun _ h => h.1), supported_transfer hm' hp hb
      (fun y hy => (h₁ y hy).2) (fun z hz => (h₂ z hz).2) ?_⟩
  exact he'.mono fun _ h => congrArg₂ (· + ·) h.1 (congrArg (· ^ 2) h.2)

private lemma sub_support {Y : Type*} [TopologicalSpace Y]
    {u v : Y → ℝ} {S : Set Y} (hu : tsupport u ⊆ S) (hv : tsupport v ⊆ S) :
    tsupport (u - v) ⊆ S :=
  (tsupport_binop_subset (· - ·) (sub_self (0 : ℝ)) u v).trans (union_subset hu hv)

omit [SigmaCompactSpace M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
private lemma extend_agrees (P : NativeSublevelPatch ρ l x) {U : Set M}
    (hs : U ⊆ P.coord.source) (u : M → ℝ) :
    EqOn u (nativePatchExtension P.coord u ∘ P.coord) U := by
  intro y hy
  exact ((extend_at P.coord u (P.coord.map_source (hs hy))).trans
    (congrArg u (P.coord.left_inv (hs hy)))).symm

omit [SigmaCompactSpace M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma return_support (P : NativeSublevelPatch ρ l x) {U : Set M}
    (hs : U ⊆ P.coord.source) {w : ℝ × EuclideanSpace ℝ (Fin P.n) → ℝ}
    (hc : HasCompactSupport w) (ho : tsupport w ⊆ P.coord '' U) :
    tsupport (nativePatchExtension P.coord.symm w) ⊆ U := by
  have ht : tsupport w ⊆ P.coord.target := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := ho hz
    exact P.coord.map_source (hs hy)
  intro y hy
  obtain ⟨z, hz, rfl⟩ := extend_support P.coord.symm w hc ht hy
  obtain ⟨a, ha, rfl⟩ := ho hz
  exact (P.coord.left_inv (hs ha)).symm ▸ ha

private lemma patch_density (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (P : NativeSublevelPatch ρ l x) (hr : RegularLevel (E := E) ρ l)
    (hd : nativeInwardGraphDensity P.n) (u : M → ℝ)
    (ht : nativeSublevelPatchTrace g ρ l P.K u) : nativeSublevelDensity g ρ l u := by
  let X := ℝ × EuclideanSpace ℝ (Fin P.n)
  let : MeasurableSpace X := borel X
  let H := {z : X | 0 < z.1}
  let F := nativePatchExtension P.coord u
  let L := P.coord '' P.K
  obtain ⟨h, U, hm⟩ := native_patch_metric g P
  let O := P.coord '' U
  have hk : P.K ⊆ U := hm.2.1
  have hs : U ⊆ P.coord.source := hm.2.2.1
  have ho : IsOpen O := hm.2.2.2.1
  have hl : L ⊆ O := image_mono hk
  have hi := native_patch_integral g P hr h U hm
  obtain ⟨_, hc, _, hL, hF, hz, _, v, hv, hw, hvint, hvlim⟩ :=
    (native_patch_transport P).1 g u ht
  have hu : ∀ y, ρ y < l → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ u y := ht.1.1
  have hsu : tsupport u ⊆ U := ht.2.1.trans hk
  have hsf : tsupport F ⊆ O := hL.trans hl
  have he := extend_agrees P hs u
  have hgi := (hi u F hsu hsf hu hF he).2.1.mp (ht.1.2.2.1.add ht.1.2.2.2.1)
  let w := fun j => nativePatchExtension P.coord (v j)
  have htrial (j : ℕ) := (hi (u - (v j : M → ℝ)) (F - w j)
    (sub_support hsu (((hv j).trans inter_subset_left).trans hk))
    (sub_support hsf (((hw j).2.1.trans inter_subset_left).trans hl))
    (fun y hy => (hu y hy).sub ((v j).contMDiff y))
    (hF.sub (hw j).1.contDiffOn)
    (fun y hy => congrArg₂ (· - ·) (he hy) (extend_agrees P hs (v j) hy))).1
  have hd' := hd h O L ho hc hl F hL hF hz hgi
    ⟨w, fun j => ⟨(hw j).1, (hw j).2.1⟩, fun j => (htrial j).1.mp (hvint j),
      hvlim.congr (fun j => (htrial j).2)⟩
  unfold nativeSublevelDensity
  intro μ ε hε
  obtain ⟨a, ha, hac, hao, haz, hai, hab⟩ := hd' ε hε
  have hat : tsupport a ⊆ P.coord.target := by
    intro z hz'
    obtain ⟨y, hy, rfl⟩ := hao hz'
    exact P.coord.map_source (hs hy)
  let b := nativePatchExtension P.coord.symm a
  obtain ⟨hb, _, _, hbz, _⟩ := (native_patch_transport P).2 a ha hac hat haz
  have hba : EqOn b (a ∘ P.coord) U := fun _ hy => extend_at P.coord.symm a (hs hy)
  have herr := (hi (b - u) (a - F)
    (sub_support (return_support P hs hac hao) hsu) (sub_support hao hsf)
    (fun y hy => (hb y).sub (hu y hy)) (ha.contDiffOn.sub hF)
    (fun _ hy => congrArg₂ (· - ·) (hba hy) (he hy))).2
  exact ⟨⟨b, hb⟩, hbz, herr.1.mpr hai, herr.2.trans_le hab⟩

/-- A density theorem for smooth metrics on product spaces suffices at
every original boundary point. All constants may depend on the patch. -/
theorem native_inward_graph (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeInwardGraphContract g := by
  intro hd ρ l hc hr x hx
  obtain ⟨P, hP⟩ := native_sublevel_patch ρ l hc hr x hx
  exact ⟨P.U, P.isOpen_U, P.mem_U, fun u hu hs =>
    patch_density g P hr (hd P.n) u (hP g u hu hs)⟩

end DifferentialGeometry.PDE.RicciFlow
end
