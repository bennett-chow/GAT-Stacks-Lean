/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatThirdCutoff
import DifferentialGeometry.Geometry.Metric.Family.CovariantDerivativeBounds

/-!
# Joint smoothness of `|∇³u|²` along a Ricci flow

For a Ricci flow `S` and a solution `u` of the heat equation, `(t, x) ↦ |∇³u_t|²_{g_t}(x)` is
smooth on `(D.regular ∩ Du.regular) × M`.

`∇³u = ∇²_{g_t}(du_t)` is an iterated Levi-Civita derivative of the one-form `du_t`. In a
coordinate frame its components are built from the Christoffel symbols of `g_t`, which are jointly
smooth (`connectionComponents_contMDiffOn`), and the frame derivatives of `du_t`, which are
jointly smooth (`contMDiffAt_partial_mvfderiv_apply_infty`). The two coordinate lemmas below are
the time-dependent versions of DifferentialGeometry's private
`tensor_iterCov_components_contMDiffOn` and `tensor_iterCov_normSq_contMDiffOn`; the same
statements are proved in the pinned package as `GC.Geometry.iterCov_family_components_contMDiffOn`
and `GC.Geometry.family_normSq_contMDiffOn` (Thurston files that are not built here).
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.StdParabolic

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Coordinate components of `∇^k_{g(t)} A(t)` are jointly smooth when those of `A(t)` are. -/
theorem iterCov_family_components_jointSmooth
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {r : ℕ} (A : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r) (x₀ : M)
    (hbase : ∀ n : Fin r → CoordinateIdx (𝕜 := ℝ) E,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => frameComp0S (A p.1) (coordinateFrameAt (I := I) x₀) p.2 n)
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀))
    (k : ℕ) (n : Fin (r + k) → CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => iterCov (g p.1) r (A p.1) k p.2
        (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  have hsub : chartLeviCivitaGoodSet (I := I) x₀ ⊆ coordinateFrameSet (I := I) x₀ :=
    fun _ hx => chartLeviCivitaGoodSet_mem_baseSet hx
  have hc := iterCovComp_joint_contMDiffOn J (chartLeviCivitaGoodSet (I := I) x₀)
    (chartLeviCivitaGoodSet_isOpen (I := I) x₀) (coordinateFrameAt (I := I) x₀)
    (fun i => ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn i).mono hsub)
    (fun t x => christoffelSymbolInFrame (leviCivitaConnectionOfMetric (g t))
      (coordinateFrameAt (I := I) x₀) (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x)
    (fun t => frameComp0S (A t) (coordinateFrameAt (I := I) x₀))
    (fun i j l => connectionComponents_contMDiffOn g J hgram hJ x₀ i j l)
    hbase k n
  apply hc.congr
  intro p hp
  exact (iterCovComp_eq_iterCov (g p.1) (A p.1) (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀) (coordinateFrameSet_open (I := I) x₀)
    k (hsub hp.2) n).symm

omit [T2Space M] in
/-- A family of tensor fields with jointly smooth coordinate components has a jointly smooth
squared norm. -/
theorem family_normSq_jointSmooth
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {s : ℕ} (B : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (hB : ∀ (x₀ : M) (n : Fin s → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => B p.1 p.2 (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S (g p.1) p.2 s (B p.1 p.2)) (J ×ˢ (univ : Set M)) := by
  classical
  intro p hp
  let u := chartLeviCivitaGoodSet (I := I) p.2
  let frame := coordinateFrameAt (I := I) p.2
  let inv := fun q : ℝ × M => fun i j : CoordinateIdx (𝕜 := ℝ) E =>
    inverseMetricFlatModelInChartComponent (g q.1) p.2 i j (extChartAt I p.2 q.2)
  let comp := fun q : ℝ × M => fun n : Fin s → CoordinateIdx (𝕜 := ℝ) E =>
    B q.1 q.2 (frameTuple frame q.2 n)
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => ∑ ns : Fin s → CoordinateIdx (𝕜 := ℝ) E,
        ∑ ms : Fin s → CoordinateIdx (𝕜 := ℝ) E,
          (∏ i : Fin s, inv q (ns i) (ms i)) * comp q ns * comp q ms) (J ×ˢ u) := by
    intro q hq
    refine ContMDiffWithinAt.sum fun ns _ => ContMDiffWithinAt.sum fun ms _ => ?_
    exact ((ContMDiffWithinAt.prod fun i _ =>
      inverseComponents_contMDiffOn g J hgram p.2 (ns i) (ms i) q hq).mul
        (hB p.2 ns q hq)).mul (hB p.2 ms q hq)
  have hn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => normSq0S (g q.1) q.2 s (B q.1 q.2)) (J ×ˢ u) := by
    apply hs.congr
    intro q hq
    have hx := chartLeviCivitaGoodSet_mem_baseSet hq.2
    rw [normSq0S_eq_coord (g q.1) q.2 s (coordinateFrameAtBasis (I := I) p.2 hx)
      (inv q) (gInvBasisAt (g q.1) p.2 hx)]
    have hb (slots : Fin s → CoordinateIdx (𝕜 := ℝ) E) :
        (fun j => coordinateFrameAtBasis (I := I) p.2 hx (slots j)) =
          frameTuple frame q.2 slots := by
      funext j
      exact coordinateFrameAt_basis_apply (I := I) p.2 hx (slots j)
    simp only [coordInner0S, tensor0SComponent_apply, hb]
    rfl
  have hx : p.2 ∈ u := self_mem_chartLeviCivitaGoodSet (I := I) p.2
  apply (hn p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin
  have hu : {q : ℝ × M | q.2 ∈ u} ∈ 𝓝 p :=
    ((chartLeviCivitaGoodSet_isOpen (I := I) p.2).preimage continuous_snd).mem_nhds hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu] with q hq hqu
  exact ⟨hq.1, hqu⟩

end Coordinates

section Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- The Levi-Civita Hessian section is the covariant derivative of `du`. -/
theorem hessianSec_eq_covStep_duSec (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    hessianSec (metricCov g) (metricCov_smooth g) f hf = covStep g 1 (duSec f hf) :=
  DFunLike.ext _ _ fun x => by rw [hessianSec_apply, covStep_apply]; rfl

/-- **Joint smoothness of `|∇³u|²`** on any boundaryless manifold modelled on a
finite-dimensional inner product space. -/
theorem thirdJointSmoothOn : ThirdJointSmoothOn I M := by
  classical
  intro D S hS Du u hu
  set J := D.regular ∩ Du.regular with hJdef
  have hJo : IsOpen J := D.regular_isOpen.inter Du.regular_isOpen
  have hg := hS.smoothMetric.metricCLMSection_contMDiffOn (J := J) inter_subset_left
  have hgram := chartGramMatrix_joint_contMDiffOn S.base.metric J hg
  have hu' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ) :=
    hu.jointSmooth.mono (prod_mono inter_subset_right subset_rfl)
  -- a globally smooth replacement of `u t`, equal to it on the carrier
  set v : ℝ → M → ℝ := fun t => if ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) then u t else 0 with hvdef
  have hv : ∀ t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t) := by
    intro t
    simp only [hvdef]
    split_ifs with h
    · exact h
    · exact contMDiff_const
  have hvu : ∀ t ∈ J, v t = u t := fun t ht => by
    simp [hvdef, hu.sliceSmooth t (Du.regular_subset ht.2)]
  let A : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 := fun t => duSec (v t) (hv t)
  have hbase : ∀ (x₀ : M) (n : Fin 1 → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => frameComp0S (A p.1) (coordinateFrameAt (I := I) x₀) p.2 n)
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
    intro x₀ n p hp
    have hx : p.2 ∈ coordinateFrameSet (I := I) x₀ := chartLeviCivitaGoodSet_mem_baseSet hp.2
    have hF : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) p :=
      hu'.contMDiffAt ((hJo.prod isOpen_univ).mem_nhds ⟨hp.1, mem_univ _⟩)
    have hX := (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
      (coordinateFrameSet_open (I := I) x₀) hx (n 0)
    have hd := contMDiffAt_partial_mvfderiv_apply_infty (F := fun q : ℝ × M => u q.1 q.2)
      (t := p.1) (x := p.2) hF hX
    refine (hd.contMDiffWithinAt).congr (fun q hq => ?_) ?_
    · simp only [frameComp0S_apply, A, duSec_apply, hvu q.1 hq.1]
      rw [← differential1FormFun_apply_eq_mvfderiv]
      congr 1
      funext a
      rw [Subsingleton.elim a 0]
    · simp only [frameComp0S_apply, A, duSec_apply, hvu p.1 hp.1]
      rw [← differential1FormFun_apply_eq_mvfderiv]
      congr 1
      funext a
      rw [Subsingleton.elim a 0]
  have hC := iterCov_family_components_jointSmooth S.base.metric J hJo.uniqueDiffOn hgram A
  have hN := family_normSq_jointSmooth S.base.metric J hgram
    (fun t => iterCov (S.base.metric t) 1 (A t) 2) (fun x₀ n => hC x₀ (hbase x₀) 2 n)
  refine hN.congr fun p hp => ?_
  rw [show u p.1 = v p.1 from (hvu p.1 hp.1).symm, hess3NormSq_eq _ (hv p.1),
    hessianSec_eq_covStep_duSec]
  rfl

end Flow

universe u uE

/-- **The joint smoothness half of the order-three child** `ThirdOrderHeatStatement`, proved, in
the form that statement consumes. -/
theorem thirdJointSmooth :
    ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [SigmaCompactSpace M], ThirdJointSmoothOn 𝓘(ℝ, E) M := by
  intro E _ _ _ M _ _ _ _ _
  exact thirdJointSmoothOn

end Bamler.StdParabolic
