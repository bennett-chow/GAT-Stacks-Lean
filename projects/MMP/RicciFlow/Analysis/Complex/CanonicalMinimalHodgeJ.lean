/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalCovectorJ
import RicciFlow.Geometry.Operator.PhysicalMinimalHodgeForm

/-! # Canonical J on the physical minimal Hodge form

The domain is the closure of the actual joint `(α,dα,δα)` graph. The energy
identity is integrated; the individual pointwise derivative terms need not be invariant.
-/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.ComplexDifferential.CanonicalMinimalHodgeJ
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The real structure is induced by the original complex atlas. -/
local instance realManifoldInstance : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The existing physical tensor dictionary identifies compact alternating one-forms. -/
def coreEquiv (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (hB : CoreMapIdentities B) :
    compactForms (I := 𝓘(ℝ, E)) (M := M) 1 ≃ₗ[ℝ] SmoothCcTensor g 0 1 :=
  LinearEquiv.ofBijective B.one hB.2.2.2.2.2.1

/-- Canonical J on the actual compact form core, using its faithful physical tensor map. -/
def coreAction (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (hB : CoreMapIdentities B) :
    compactForms (I := 𝓘(ℝ, E)) (M := M) 1 →ₗ[ℝ]
      compactForms (I := 𝓘(ℝ, E)) (M := M) 1 :=
  (coreEquiv g B hB).symm.toLinearMap.comp
    ((CanonicalCovectorJ.coreJ g).comp (coreEquiv g B hB).toLinearMap)

/-- The compact action has exactly the already produced native tensor J image. -/
theorem coreAction_one (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (α : compactForms (I := 𝓘(ℝ, E)) (M := M) 1) :
    B.one (coreAction g B hB α) = CanonicalCovectorJ.coreJ g (B.one α) := by
  exact (coreEquiv g B hB).apply_symm_apply _

/-- The physical core action squares to minus the original form. -/
theorem coreAction_sq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (α : compactForms (I := 𝓘(ℝ, E)) (M := M) 1) :
    coreAction g B hB (coreAction g B hB α) = -α := by
  apply (coreEquiv g B hB).injective
  change B.one (coreAction g B hB (coreAction g B hB α)) = B.one (-α)
  rw [coreAction_one, coreAction_one, CanonicalCovectorJ.coreJ_coreJ, map_neg]

/-- The tensor dictionary has the same one-slot covector at every point. -/
theorem coreSection_one (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (α : compactForms (I := 𝓘(ℝ, E)) (M := M) 1) (x : M) :
    CanonicalCovectorJOriginal.coreSection g (B.one α) x = asCovector α.val x := by
  ext v
  exact hB.1 α x (fun _ => v)

/-- Literal pullback by canonical J on the original real cotangent fibers. -/
theorem coreAction_asCovector (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (α : compactForms (I := 𝓘(ℝ, E)) (M := M) 1) (x : M) :
    asCovector (coreAction g B hB α).val x =
      (asCovector α.val x).comp (ComplexManifold.canonicalRealTangentJ x) := by
  rw [← coreSection_one g B hB, coreAction_one]
  rw [CanonicalCovectorJ.coreSection_coreJ]
  change (CanonicalCovectorJOriginal.coreSection g (B.one α) x).comp _ = _
  rw [coreSection_one g B hB]

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
private theorem covector_zero_iff (α : DifferentialForm 𝓘(ℝ, E) M 1) (x : M) :
    asCovector α x = 0 ↔ α x = 0 := by
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, E) x) (F := ℝ) (0 : Fin 1)
  change e.symm (α x) = 0 ↔ α x = 0
  exact map_eq_zero_iff e.symm e.symm.injective

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
private theorem form_eq_of_covector (α β : DifferentialForm 𝓘(ℝ, E) M 1)
    (h : ∀ x, asCovector α x = asCovector β x) : α = β := by
  apply ContMDiffSection.ext
  intro x
  exact (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, E) x) (F := ℝ) (0 : Fin 1)).symm.injective (h x)

/-- Pullback preserves the actual nonzero locus, hence the original compact support. -/
theorem coreAction_support (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (α : compactForms (I := 𝓘(ℝ, E)) (M := M) 1) :
    closure {x : M | (coreAction g B hB α).val x ≠ 0} =
      closure {x : M | α.val x ≠ 0} := by
  congr 1
  ext x
  apply not_congr
  rw [← covector_zero_iff, coreAction_asCovector]
  exact (CanonicalCovectorJ.jstar_eq_zero_iff (asCovector α.val) x).trans
    (covector_zero_iff α.val x)

omit [SigmaCompactSpace M] in
/-- Original Kähler geometry supplies all hypotheses of the physical Hodge commutator. -/
theorem canonical_parallelOrthogonal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) :
    IsParallelOrthogonalComplex g (fun x : M => ComplexManifold.canonicalRealTangentJ x) := by
  refine ⟨(ComplexManifold.canonicalRealTangentJ (E := E) (M := M)).contMDiff_toFun,
    fun x v w => ⟨ComplexManifold.canonicalRealTangentJ_sq x v, hg.1 x v w⟩, ?_, ?_⟩
  · intro X hX x v
    exact CanonicalKahler.localParallel_of_closed g hg.1 hg.2 X x (hX x) v
  · exact CanonicalKahlerRicciCompatibility.ricciSharp_canonicalJ g hg.1 hg.2

/-- The original local Hodge expression commutes with this exact compact-core action. -/
theorem coreAction_hodgeHeat (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (α : compactForms (I := 𝓘(ℝ, E)) (M := M) 1) (x : M) :
    hodgeHeat g (coreAction g B hB α).val x =
      (hodgeHeat g α.val x).comp (ComplexManifold.canonicalRealTangentJ x) := by
  obtain ⟨β, hβ, hheat⟩ := parallelJCompatibility g
    (fun y : M => ComplexManifold.canonicalRealTangentJ y)
    (canonical_parallelOrthogonal g hg) α.val
  have he : β = (coreAction g B hB α).val := form_eq_of_covector _ _ fun y =>
    (hβ y).trans (coreAction_asCovector g B hB α y).symm
  simpa only [he] using hheat x

/-- The compact alternating-form action agrees with the SAME physical L² J. -/
theorem coreAction_oneL2 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (α : compactForms (I := 𝓘(ℝ, E)) (M := M) 1) :
    oneL2 B (coreAction g B hB α) = CanonicalCovectorJ.l2JEquiv g hg.1 (oneL2 B α) := by
  change ((B.one (coreAction g B hB α)) : CovectorL2 g) = _
  rw [coreAction_one]
  exact (CanonicalCovectorJ.l2J_core g hg.1 (B.one α)).symm

/-- Compact-core mass pairing is invariant for the original physical metric. -/
theorem coreAction_mass (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (α β : compactForms (I := 𝓘(ℝ, E)) (M := M) 1) :
    ⟪oneL2 B (coreAction g B hB α), oneL2 B (coreAction g B hB β)⟫_ℝ =
      ⟪oneL2 B α, oneL2 B β⟫_ℝ := by
  rw [coreAction_oneL2 g hg B hB, coreAction_oneL2 g hg B hB]
  exact (CanonicalCovectorJ.l2JEquiv g hg.1).inner_map_map _ _

/-- The measurable structure is the Borel structure of the original manifold. -/
local instance canonicalMeasurableSpace : MeasurableSpace M := borel M
/-- The physical measure has the original Borel dictionary. -/
local instance canonicalBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Green's formula gives INTEGRATED Hodge-energy invariance on the genuine compact core. -/
theorem coreAction_energy (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (α β : compactForms (I := 𝓘(ℝ, E)) (M := M) 1) :
    Integrable (derivativePair g (coreAction g B hB α).val (coreAction g B hB β).val)
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g) ∧
    coreEnergy g (coreAction g B hB α).val (coreAction g B hB β).val =
      coreEnergy g α.val β.val := by
  have hG := (physicalMinimalHodgeForm g).1.2
  refine ⟨(hG _ _).1, ?_⟩
  rw [(hG _ _).2.2, (hG α β).2.2]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [coreAction_hodgeHeat g hg B hB, coreAction_asCovector]
  have hneg : -((hodgeHeat g α.val x).comp (ComplexManifold.canonicalRealTangentJ x)) =
      (-(hodgeHeat g α.val x)).comp (ComplexManifold.canonicalRealTangentJ x) := rfl
  rw [hneg]
  exact CanonicalCovectorJ.pair_jstar g hg.1 x _ _

/-- The literal graph inner product is physical mass plus the actual Hodge form. -/
theorem graph_inner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (u v : graphDomain B) :
    ⟪u, v⟫_ℝ = ⟪realize B u, realize B v⟫_ℝ + Minimal.energy B u v := by
  exact WithLp.prod_inner_apply u.val v.val

/-- The integrated Green identity gives the exact graph inner product on the core. -/
theorem coreAction_graph_inner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (α β : compactForms (I := 𝓘(ℝ, E)) (M := M) 1) :
    ⟪coreInclusion B (coreAction g B hB α), coreInclusion B (coreAction g B hB β)⟫_ℝ =
      ⟪coreInclusion B α, coreInclusion B β⟫_ℝ := by
  obtain ⟨_, _, _, _, _, hcore, _, _, _, _, he, _⟩ := hF
  rw [graph_inner, graph_inner, (hcore _).1, (hcore _).1, (hcore α).1, (hcore β).1,
    coreAction_mass g hg B hB, he, he, (coreAction_energy g hg B hB α β).2]

/-- Norm equality needed by dense extension is derived, not assumed. -/
theorem coreAction_graph_norm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (α : compactForms (I := 𝓘(ℝ, E)) (M := M) 1) :
    ‖coreInclusion B (coreAction g B hB α)‖ = ‖coreInclusion B α‖ := by
  have h := coreAction_graph_inner g hg B hB hF α α
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (coreInclusion B (coreAction g B hB α)),
    norm_nonneg (coreInclusion B α)]

/-- The compact canonical J extends to the actual closed joint Hodge graph. -/
def graphJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    graphDomain B →ₗᵢ[ℝ] graphDomain B :=
  letI : CompleteSpace (graphDomain B) := hF.1
  ((coreInclusion B).comp (coreAction g B hB)).extendOfIsometry hF.2.1
    (coreAction_graph_norm g hg B hB hF)

/-- The extension has its exact compact alternating-form values. -/
theorem graphJ_core (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (α : compactForms (I := 𝓘(ℝ, E)) (M := M) 1) :
    graphJ g hg B hB hF (coreInclusion B α) = coreInclusion B (coreAction g B hB α) := by
  let : CompleteSpace (graphDomain B) := hF.1
  exact LinearMap.extendOfIsometry_eq
    ((coreInclusion B).comp (coreAction g B hB)) hF.2.1
    (coreAction_graph_norm g hg B hB hF) α

/-- The extension still squares to minus identity on every element of the minimal domain. -/
theorem graphJ_sq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) (u : graphDomain B) :
    graphJ g hg B hB hF (graphJ g hg B hB hF u) = -u := by
  apply congrFun (hF.2.1.equalizer
    ((graphJ g hg B hB hF).continuous.comp (graphJ g hg B hB hF).continuous)
    continuous_neg ?_) u
  funext α
  change graphJ g hg B hB hF (graphJ g hg B hB hF (coreInclusion B α)) =
    -coreInclusion B α
  rw [graphJ_core, graphJ_core, coreAction_sq, map_neg]

/-- The actual minimal-domain J is a surjective real linear isometry. -/
def graphJEquiv (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) :
    graphDomain B ≃ₗᵢ[ℝ] graphDomain B :=
  LinearIsometryEquiv.ofSurjective (graphJ g hg B hB hF) fun u =>
    ⟨-graphJ g hg B hB hF u, by
      change (graphJ g hg B hB hF).toLinearMap (-graphJ g hg B hB hF u) = u
      rw [(graphJ g hg B hB hF).toLinearMap.map_neg]
      exact congrArg Neg.neg (graphJ_sq g hg B hB hF u) |>.trans (neg_neg u)⟩

/-- The SAME native L² realization intertwines the produced minimal-domain action. -/
theorem realize_graphJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) (u : graphDomain B) :
    realize B (graphJEquiv g hg B hB hF u) =
      CanonicalCovectorJ.l2JEquiv g hg.1 (realize B u) := by
  apply congrFun (hF.2.1.equalizer
    ((realize B).continuous.comp (graphJEquiv g hg B hB hF).continuous)
    ((CanonicalCovectorJ.l2JEquiv g hg.1).continuous.comp (realize B).continuous) ?_) u
  funext α
  change realize B (graphJ g hg B hB hF (coreInclusion B α)) = _
  rw [graphJ_core]
  exact coreAction_oneL2 g hg B hB α

/-- The actual closed Hodge form, not just its shifted graph norm, is preserved. -/
theorem graphJ_energy (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) (u v : graphDomain B) :
    Minimal.energy B (graphJEquiv g hg B hB hF u) (graphJEquiv g hg B hB hF v) =
      Minimal.energy B u v := by
  have h := (graphJEquiv g hg B hB hF).inner_map_map u v
  rw [graph_inner, graph_inner, realize_graphJ, realize_graphJ,
    (CanonicalCovectorJ.l2JEquiv g hg.1).inner_map_map] at h
  exact add_left_cancel h

/-- The surjective version retains the square identity on the whole native domain. -/
theorem graphJEquiv_sq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) (u : graphDomain B) :
    graphJEquiv g hg B hB hF (graphJEquiv g hg B hB hF u) = -u :=
  graphJ_sq g hg B hB hF u

/-- The inverse on the actual closed graph is the negative of canonical J. -/
theorem graphJEquiv_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) (u : graphDomain B) :
    (graphJEquiv g hg B hB hF).symm u = -graphJEquiv g hg B hB hF u := by
  apply (graphJEquiv g hg B hB hF).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_neg, graphJEquiv_sq, neg_neg]

/-- Literal derivative coordinates recover the diagonal form without a regularity premise. -/
theorem energy_diagonal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (u : graphDomain B) :
    Minimal.energy B u u = ‖(derivatives B u).fst‖ ^ 2 + ‖(derivatives B u).snd‖ ^ 2 := by
  change ⟪derivatives B u, derivatives B u⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq]
  exact WithLp.prod_norm_sq_eq_of_L2 _

/-- Canonical J preserves membership in the physical realized minimal Hodge domain. -/
theorem graphJ_range (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) (x : CovectorL2 g) :
    x ∈ range (realize B) ↔ CanonicalCovectorJ.l2JEquiv g hg.1 x ∈ range (realize B) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨graphJEquiv g hg B hB hF u, realize_graphJ g hg B hB hF u⟩
  · rintro ⟨u, hu⟩
    refine ⟨-graphJEquiv g hg B hB hF u, ?_⟩
    have hn := (realize B).map_neg (graphJEquiv g hg B hB hF u)
    rw [hn, realize_graphJ, hu]
    change -CanonicalCovectorJ.l2J g hg.1 (CanonicalCovectorJ.l2J g hg.1 x) = x
    rw [CanonicalCovectorJ.l2J_sq, neg_neg]

/-- The extension is unique among continuous linear maps with its actual compact values. -/
theorem graphJ_unique (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (K : graphDomain B →L[ℝ] graphDomain B)
    (hK : ∀ α, K (coreInclusion B α) = coreInclusion B (coreAction g B hB α)) :
    K = (graphJEquiv g hg B hB hF).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply DFunLike.ext
  intro u
  apply congrFun (hF.2.1.equalizer K.continuous (graphJEquiv g hg B hB hF).continuous ?_) u
  funext α
  exact (hK α).trans (graphJ_core g hg B hB hF α).symm

/-- The unshifted form is symmetric on its literal native domain. -/
theorem energy_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (u v : graphDomain B) : Minimal.energy B u v = Minimal.energy B v u := by
  change ⟪derivatives B u, derivatives B v⟫_ℝ = ⟪derivatives B v, derivatives B u⟫_ℝ
  exact real_inner_comm _ _

/-- The canonical action is skew-adjoint for the actual minimal Hodge form. -/
theorem graphJ_energy_skew (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) (u v : graphDomain B) :
    Minimal.energy B (graphJEquiv g hg B hB hF u) v =
      -Minimal.energy B u (graphJEquiv g hg B hB hF v) := by
  have he := graphJ_energy g hg B hB hF u (graphJEquiv g hg B hB hF v)
  rw [graphJEquiv_sq] at he
  have hn := (Minimal.energy B (graphJEquiv g hg B hB hF u)).map_neg v
  rw [hn] at he
  linarith

/-- The diagonal imaginary contribution to the physical Hermitian form vanishes. -/
theorem graphJ_energy_self (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B) (u : graphDomain B) :
    Minimal.energy B (graphJEquiv g hg B hB hF u) u = 0 := by
  have h := graphJ_energy_skew g hg B hB hF u u
  rw [energy_symm g B u] at h
  linarith

/-- Every entire compact-core approximating sequence is carried to its J sequence. -/
theorem graphJ_tendsto_core (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hF : ClosedFormContract B)
    (α : ℕ → compactForms (I := 𝓘(ℝ, E)) (M := M) 1) (u : graphDomain B)
    (hα : Tendsto (fun n => coreInclusion B (α n)) atTop (𝓝 u)) :
    Tendsto (fun n => coreInclusion B (coreAction g B hB (α n))) atTop
      (𝓝 (graphJEquiv g hg B hB hF u)) := by
  have h := ((graphJEquiv g hg B hB hF).continuous.tendsto u).comp hα
  have he : (fun n => graphJEquiv g hg B hB hF (coreInclusion B (α n))) =
      (fun n => coreInclusion B (coreAction g B hB (α n))) :=
    funext (fun n => graphJ_core g hg B hB hF (α n))
  exact he ▸ h
end DifferentialGeometry.ComplexDifferential.CanonicalMinimalHodgeJ
