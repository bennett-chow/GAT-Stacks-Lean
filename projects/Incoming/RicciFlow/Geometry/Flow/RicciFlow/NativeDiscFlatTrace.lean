/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFlatChart

/-! # Tracing flat contact in a physical orthonormal frame -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- From the disc identities to two physical Laplacians,
with half the real trace as map energy. -/
def nativeDiscFlatTraceContract (g : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler g →
  ∀ {β : Type*} [Fintype β] (f : M → EuclideanSpace ℂ β) (L : M → ℝ)
    (c : OpenPartialHomeomorph M E) (z : E),
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ β) ∞ f →
    ContMDiff II 𝓘(ℝ) ∞ L → c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M → z ∈ c.target →
    let x := c.symm z
    let d := fun y => 1 + ‖f y‖ ^ 2
    let u := Real.log ∘ d
    let B := fun w => nativeDiscLevi (L ∘ c.symm) z w
    let A := fun w => 2 * ‖fderiv ℂ (f ∘ c.symm) z w‖ ^ 2
    let : InnerProductSpace ℝ (EuclideanSpace ℂ β) := InnerProductSpace.complexToReal
    let e := CurvedMapEnergy.energy g (euclideanMetric (E := EuclideanSpace ℂ β)) f x
    let Δ := laplacian (LeviCivita g) g
    (∀ w, B w = nativeDiscLevi (u ∘ c.symm) z w) →
    (∀ w, A w ≤ d x ^ 2 * B w) →
    ContMDiff II 𝓘(ℝ) ∞ u ∧ Δ L x = Δ u x ∧ 4 * e ≤ d x ^ 2 * Δ L x ∧
      ((∀ w, B w = A w) → Δ L x = 4 * e)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma disc_norm_log_smooth {β : Type*} [Fintype β] (f : M → EuclideanSpace ℂ β)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ β) ∞ f) :
    ContMDiff II 𝓘(ℝ) ∞ (fun y => Real.log (1 + ‖f y‖ ^ 2)) := by
  have hr := SchwarzPotential.contMDiff_real_of_complex hf
  intro y
  have hp : 0 < 1 + ‖f y‖ ^ 2 := by positivity
  exact (Real.contDiffAt_log.mpr hp.ne').contMDiffAt.comp y
    (contMDiffAt_const.add (((contDiff_norm_sq ℂ).contMDiff.comp hr) y))

omit [SigmaCompactSpace M] in
/-- Each real frame vector is the derivative of one chart
direction. Both Hessians and the flat differential use that vector. -/
theorem native_disc_flat_trace (g : SmoothRiemannianMetric II M) :
    nativeDiscFlatTraceContract g := by
  intro hg β _ f L c z hf hl hc hz x d u B A hreal e Δ he hle
  have hu : ContMDiff II 𝓘(ℝ) ∞ u := disc_norm_log_smooth f hf
  have h₁ := native_disc_germ_hessian g hg ⊤ L hl.contMDiffOn
  have h₂ := native_disc_germ_hessian g hg ⊤ u hu.contMDiffOn
  have ht := ComplexManifold.maximalAtlas_real hc
  have hd : c.MDifferentiable II II :=
    ⟨(contMDiffOn_of_mem_maximalAtlas ht).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas ht).mdifferentiableOn (by simp)⟩
  have hc' := contMDiffAt_symm_of_mem_maximalAtlas hc hz
  have hh := mfderiv_comp z ((SchwarzPotential.contMDiff_real_of_complex hf).mdifferentiable
    (by simp) x) (hd.mdifferentiableAt_symm hz)
  have hfc : ContDiffAt ℂ ∞ (f ∘ c.symm) z :=
    contMDiffAt_iff_contDiffAt.mp ((hf x).comp z hc')
  rw [mfderiv_eq_fderiv] at hh
  have hfc' : ContDiffAt ℂ ∞ (f ∘ c.toPartialEquiv.invFun) z := hfc
  rw [(hfc'.differentiableAt (by simp)).fderiv_restrictScalars ℝ] at hh
  let P := fun v : TangentSpace II x =>
    2 * ‖(show EuclideanSpace ℂ β from mfderiv II 𝓘(ℝ, EuclideanSpace ℂ β) f x v)‖ ^ 2
  have hv (v : TangentSpace II x) :
      hermitianHessian g L x v v = hermitianHessian g u x v v ∧
      P v ≤ d x ^ 2 * hermitianHessian g L x v v ∧
      ((∀ w, B w = A w) → hermitianHessian g L x v v = P v) := by
    obtain ⟨w, rfl⟩ := (hd.symm.mfderiv_bijective hz).2 v
    have hP : A w = P (mfderiv II II c.symm z w) :=
      congrArg (fun v : EuclideanSpace ℂ β => 2 * ‖v‖ ^ 2) (DFunLike.congr_fun hh w)
    have hB := h₁.1 c.symm z (Set.mem_univ _) hc' w
    have hU := h₂.1 c.symm z (Set.mem_univ _) hc' w
    exact ⟨hB.trans ((he w).trans hU.symm), hP.symm.trans_le
      ((hle w).trans_eq (congrArg (d x ^ 2 * ·) hB.symm)),
      fun hs => hB.trans ((hs w).trans hP)⟩
  let b := smoothOrthoFrameBasis g x
  have ho : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [b, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      CurvedMapEnergy.frame_orthonormal g x i j
  have hE : 4 * e = ∑ i, P (b i) := by
    unfold e CurvedMapEnergy.energy
    rw [← mul_assoc, show (4 : ℝ) * (1 / 2) = 2 by norm_num, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [b, smoothOrthoFrameBasis_apply]
    exact congrArg (2 * ·) (real_inner_self_eq_norm_sq (show EuclideanSpace ℂ β from
      mfderiv II 𝓘(ℝ, EuclideanSpace ℂ β) f x (CurvedMapEnergy.frame g x i)))
  refine ⟨hu, ?_⟩
  unfold Δ
  rw [h₁.2 x (Set.mem_univ _) b ho, h₂.2 x (Set.mem_univ _) b ho, hE, Finset.mul_sum]
  exact ⟨Finset.sum_congr rfl fun i _ => (hv (b i)).1,
    Finset.sum_le_sum fun i _ => (hv (b i)).2.1,
    fun hs => Finset.sum_congr rfl fun i _ => (hv (b i)).2.2 hs⟩

end DifferentialGeometry.PDE.RicciFlow
end
