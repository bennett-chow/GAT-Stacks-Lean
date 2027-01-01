/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePoissonSteps
import OriginalVolumePoissonSources

/-! # Finite Poisson construction in one compact class -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
variable [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open ComplexManifold

/-- Fixed-class estimates on the current solutions only. The first
bound controls the relative Hessian from below and the second
controls the quadratic remainder about the actual complex trace.
All four parameters may depend on the class and target. -/
def nativePoissonStepControl (h θ : DifferentialForm II M 2) (B : Sc) : Prop :=
  let J := canonicalRealTangentJ (E := E) (M := M)
  let A := volumeRatio θ h
  let V := fun w : Sc => manifoldDdc J w w.contMDiff
  ∃ (R : (M → ℝ) → ℝ → Prop) (r C d : ℝ),
    0 < r ∧ 0 ≤ C ∧ 0 < d ∧ R 0 0 ∧
    (∀ f a g b, R f a → R g b → R (f + g) (a + b)) ∧
    (∀ f a, R f a → ∀ x, |f x| ≤ a) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : Sc,
      let Ω := θ + V u
      ∀ (ho : IsReal11 Ω) (hop : ∀ x, PosAt Ω x),
      let G := volumeRatio Ω h
      let g := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho hop
      let ν := riemannianVolumeMeasure II M g
      ∀ e ≤ r, R (fun x => G x - (A x + t * (B x - A x))) e →
      ∀ w : Sc, (∫ x, w x ∂ν) = 0 →
        (∀ x, ΔG g w x = 2 * (B x - A x) / G x) →
        (∀ x v, -C * Ω x ![v, J x v] ≤ V w x ![v, J x v]) ∧
        ∀ s ∈ Ioc (0 : ℝ) d, (∀ x, PosAt (Ω + s • V w) x) →
          R (fun x => volumeRatio (Ω + s • V w) h x - G x -
            s * (G x * relTrace Ω (V w) x)) (C * s ^ 2)

/-- No uniform step count is imposed on different thickenings
or different positive tests. The factor one half is fixed. -/
def nativePoissonHalfContract (h θ : DifferentialForm II M 2) : Prop :=
  ∀ (hh : IsReal11 h) (hhp : ∀ x, PosAt h x),
  IsReal11 θ → (∀ x, PosAt θ x) → DifferentialForm.exteriorDerivative θ = 0 →
  let J := canonicalRealTangentJ (E := E) (M := M)
  let q := metricOfPositiveReal11Form J h canonicalRealTangentJ_sq hh hhp
  let μ := riemannianVolumeMeasure II M q
  ∀ B : Sc, (∀ x, 0 < B x) → (∫ x, B x ∂μ) = (∫ x, volumeRatio θ h x ∂μ) →
    nativePoissonStepControl h θ B →
    ∃ u : Sc, (∀ x, u x ≤ 0) ∧ (∃ x, u x = 0) ∧
      let Ω := θ + manifoldDdc J u u.contMDiff
      (∀ x, PosAt Ω x) ∧
        ∀ x, B x / 2 ≤ volumeRatio Ω h x ∧ volumeRatio Ω h x ≤ 3 * B x / 2

local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)

private def velocityForm (w : Sc) := manifoldDdc JJ w w.contMDiff

omit [Nontrivial E] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
private lemma velocity_add (u w : Sc) (s : ℝ) :
    velocityForm (u + s • w) = velocityForm u + s • velocityForm w := by
  have h : velocityForm (s • w) = s • velocityForm w :=
    manifoldDdc_smul JJ s w.contMDiff (s • w).contMDiff
  rw [← h]
  exact manifoldDdc_add JJ u.contMDiff (s • w).contMDiff (u + s • w).contMDiff

omit [Nontrivial E] [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
private lemma velocity_pos (Ω V : DifferentialForm II M 2) (hp : ∀ x, PosAt Ω x)
    {C s : ℝ} (hC : 0 ≤ C) (hs : s ∈ Ioc (0 : ℝ) (1 / (1 + C)))
    (hb : ∀ x v, -C * Ω x ![v, JJ x v] ≤ V x ![v, JJ x v]) :
    ∀ x, PosAt (Ω + s • V) x := by
  intro x v hv
  have hsc : 0 < 1 - s * C := by
    have hi := (le_div_iff₀ (by positivity : 0 < 1 + C)).mp hs.2
    linarith only [hi, hs.1]
  rw [form_add_apply, form_smul_apply]
  linarith only [mul_pos hsc (hp x v hv), mul_le_mul_of_nonneg_left (hb x v) hs.1.le]

omit [Nontrivial E] [T2Space M] in
private lemma velocity_normalize (u : Sc) :
    ∃ a : Sc, (∀ x, a x ≤ 0) ∧ (∃ x, a x = 0) ∧ velocityForm a = velocityForm u := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    u.contMDiff.continuous.continuousOn
  let v : Sc := ⟨fun _ => -u x, contMDiff_const⟩
  have hv : velocityForm v = 0 := manifoldDdc_const JJ (-u x) contMDiff_const
  refine ⟨u + v, ?_, ⟨x, add_neg_cancel (u x)⟩, ?_⟩
  · intro y
    change u y + -u x ≤ 0
    rw [← sub_eq_add_neg]
    exact sub_nonpos.mpr (hx (mem_univ y))
  have ha : velocityForm (u + v) = velocityForm u + velocityForm v :=
    manifoldDdc_add JJ u.contMDiff v.contMDiff (u + v).contMDiff
  rw [ha, hv, add_zero]

/-- The tolerance is fixed after B. Only the relative factors in the
conclusion are common to all smooth positive targets. -/
theorem native_poisson_half (h θ : DifferentialForm II M 2) :
    nativePoissonHalfContract h θ := by
  unfold nativePoissonHalfContract
  intro hh hhp ht htp hc J q μ B hB hmass hsteps
  obtain ⟨R, r, C, d, hr, hC, hd, hzero, hadd, hbound, hcontrol⟩ := hsteps
  let P := fun u : Sc => ∀ x, PosAt (θ + velocityForm u) x
  let G := fun u : Sc => volumeRatio (θ + velocityForm u) h
  let A := volumeRatio θ h
  let D := min d (1 / (1 + C))
  have hD : 0 < D := lt_min hd (by positivity)
  have hstart : ∃ u, P u ∧ G u = A := by
    have h0 : velocityForm (0 : Sc) = 0 := manifoldDdc_const JJ 0 contMDiff_const
    refine ⟨0, ?_⟩
    unfold P G
    rw [h0, add_zero]
    exact ⟨htp, rfl⟩
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    B.contMDiff.continuous.continuousOn
  have hτ : 0 < B y / 2 := half_pos (hB y)
  suffices hclose : ∃ u, P u ∧ ∀ x, |G u x - B x| ≤ B y / 2 by
    obtain ⟨u, hu, hgain⟩ := hclose
    obtain ⟨a, hneg, hmax, he⟩ := velocity_normalize u
    refine ⟨a, hneg, hmax, ?_⟩
    change P a ∧ ∀ x, B x / 2 ≤ G a x ∧ G a x ≤ 3 * B x / 2
    unfold P G
    rw [he]
    refine ⟨hu, fun x => ?_⟩
    change B x / 2 ≤ G u x ∧ G u x ≤ 3 * B x / 2
    have hmin : B y ≤ B x := hy (mem_univ _)
    have hx := abs_le.mp (hgain x)
    constructor <;> linarith only [hmin, hx.1, hx.2]
  refine native_poisson_steps P G A B R r C D hr hC hD hzero hadd hbound hstart ?_ _ hτ
  intro t ht' u hu e he herr s hs
  let Ω := θ + velocityForm u
  have ho : IsReal11 Ω := isReal11_add ht (isReal11_manifoldDdc u.contMDiff)
  have hclosed : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω velocityForm manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, hc, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  obtain ⟨w, hw, hΔ, htrace⟩ := native_square_velocity h θ Ω hh hhp ht htp ho hu
    hclosed B hmass
  obtain ⟨hl, hrem⟩ := hcontrol t ht' u ho hu e he herr w hw hΔ
  have hp := velocity_pos Ω (velocityForm w) hu hC
    ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ hl
  have heq : θ + velocityForm (u + s • w) = Ω + s • velocityForm w := by
    rw [velocity_add, ← add_assoc]
  refine ⟨u + s • w, ?_, ?_⟩
  · unfold P
    rw [heq]
    exact hp
  have ha := hrem s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ hp
  unfold G
  rw [heq]
  convert ha using 1
  funext x
  exact congrArg (fun p => volumeRatio (Ω + s • velocityForm w) h x -
    volumeRatio Ω h x - s * p) (htrace x).symm

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_poisson_half))

end DifferentialGeometry.PDE.RicciFlow
end
