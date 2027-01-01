/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedEigenTraceWeight
import RicciFlow.VolumeDichotomy.SignedEigenCovariantTrace
import RicciFlow.VolumeDichotomy.SignedReactionAlgebra

/-! # The signed reaction rows for the genuine top line and its lower two-plane -/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy

private theorem signed_two_row_error {w u z K Qw Qb S B d e : ℝ} {L : Fin 3 → ℝ}
    (h0 : |(-L 0) - (2 * (w ^ 2 + u * z) - w)| ≤ d)
    (h1 : |(-L 1) - (2 * (u ^ 2 + z * w) - u)| ≤ d)
    (h2 : |(-L 2) - (2 * (z ^ 2 + w * u) - z)| ≤ d)
    (htrace : |S - 2 * (w + (u + z))| ≤ e)
    (hw : |w| ≤ B) (hu : |u| ≤ B) (hz : |z| ≤ B)
    (hQw : Qw = (1 - S) * w - L 0 - 2 * K)
    (hQb : Qb = (1 - S) * (u + z) - L 1 - L 2 + 2 * K) :
    let b := u+z
    let c := z-u
    |Qw - ((b^2-c^2)/2-2*w*b-2*K)| ≤ d+B*e ∧
      |Qb - (-b^2+c^2+2*K)| ≤ 2*(d+B*e) := by
  intro b c
  let s := S-2*(w+b)
  have hsc (t : ℝ) (h : |t| ≤ B) : |s*t| ≤ B*e := by
    rw [abs_mul, mul_comm B]
    exact mul_le_mul htrace h (abs_nonneg _) ((abs_nonneg _).trans htrace)
  let r0 := (-L 0)-(2 * (w ^ 2 + u * z) - w)
  let r1 := (-L 1)-(2 * (u ^ 2 + z * w) - u)
  let r2 := (-L 2)-(2 * (z ^ 2 + w * u) - z)
  have hb0 := (abs_sub r0 (s*w)).trans (add_le_add h0 (hsc w hw))
  have hb1 := (abs_sub r1 (s*u)).trans (add_le_add h1 (hsc u hu))
  have hb2 := (abs_sub r2 (s*z)).trans (add_le_add h2 (hsc z hz))
  constructor
  · calc
      _ = |r0-s*w| := by rw [hQw]; dsimp only [r0,s,b,c]; congr 1; ring
      _ ≤ _ := hb0
  · calc
      _ = |(r1-s*u)+(r2-s*z)| := by rw [hQb]; dsimp only [r1,r2,s,b,c]; congr 1; ring
      _ ≤ |r1-s*u| + |r2-s*z| := abs_add_le _ _
      _ ≤ _ := by linarith only [hb1,hb2]

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- From the actual three projected tensor components, control both signed rows
with one common error budget. The smooth representatives give the true top
value and lower trace on a neighborhood, including at a lower tie. -/
theorem signed_top_and_lower_trace_reactions
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M) (b : Fin 3 → TangentSpace I x)
    (G : PotentialSynchronousFrameAt g f x b) (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (hgap : ∀ j : Fin 3, j ≠ 0 → μ j < μ 0) (hpos : 0 < μ 0)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain)
    {J d e : ℝ} (hμ : ∀ j, |μ j| ≤ J)
    (htrace : |metricScalarAt g x - 2*(μ 0+(μ 1+μ 2))| ≤ e)
    (hproj : ∀ t : Fin 3, let (i,j) := horizontalHodgePair t
      |-(inducedTensorDriftLaplacian g f (potentialUnitNormal g f) (metricRm04 g)
        (signedDifferentiationFrame g hdim x)
        ![G.horizontal i,G.horizontal j,G.horizontal j,G.horizontal i] x) -
        (2*(μ t^2 + μ i*μ j) - μ t)| ≤ d) :
    let A := horizontalHodgeSectionalMatrix g G.horizontal
    let w := fun y => Matrix.trace (A y * topLineProjection (A y))
    let K := ∑ i, ∑ j ∈ Finset.univ.erase (0:Fin 3), (mvfderiv I (fun y => A y j 0) x
      (signedDifferentiationFrame g hdim x i x))^2 / (μ 0-μ j)
    let l := μ 1 + μ 2
    let c := μ 2 - μ 1
    ∃ W B : C^∞⟮I, M; ℝ⟯, (∀ y, 0 < W y) ∧ (W : M → ℝ) =ᶠ[𝓝 x] w ∧
      (B : M → ℝ) =ᶠ[𝓝 x] (fun y => (A y).trace-w y) ∧
      |calibrationOperator g f W x - ((l^2-c^2)/2-2*μ 0*l-2*K)| ≤ d+J*e ∧
      |calibrationOperator g f B x - (-l^2+c^2+2*K)| ≤ 2*(d+J*e) ∧ 0 ≤ K := by
  intro A w K l c
  obtain ⟨W,B,hW,hw,hb,hqw,hqb,hK⟩ := exists_signed_eigen_trace_weights g f hdim x b G μ
    hdiag hgap hpos hdom
  let L := fun k => signedScalarDriftAt g f (fun y => A y k k) x
  have hL (k : Fin 3) :
      |(-L k) - (2*(μ k^2+μ (horizontalHodgePair k).1*μ (horizontalHodgePair k).2)-μ k)| ≤ d := by
    have h := horizontalHodge_potentialNormal_induced_drift_eq_scalar_drift g f hdim x b G μ hdiag k
    change _ = L k at h
    rw [← h]
    exact hproj k
  obtain ⟨ht,hl⟩ := signed_two_row_error (L := L) (w := μ 0) (u := μ 1) (z := μ 2)
    (K := K) (hL 0) (hL 1) (hL 2) htrace (hμ 0) (hμ 1) (hμ 2) hqw hqb
  exact ⟨W,B,hW,hw,hb,ht,hl,hK⟩

end RicciFlow.VolumeDichotomy
