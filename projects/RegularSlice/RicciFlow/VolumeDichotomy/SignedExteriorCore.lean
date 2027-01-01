/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorEigenSystem
import RicciFlow.VolumeDichotomy.SignedCoreOperator

/-! # The exterior signed test with a uniform radial and regularization error -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy

private theorem exists_signed_core_error_constant {a : ℝ} (ha : 0 < a) (C : ℝ)
    (N A α : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ w ∈ Icc a C, ∀ b ∈ Icc (-2*C) (2*C),
      (|1-2*b-A*(b/w)^2| + |-N-2*w+2*A*(b/w)| + α + |-(2*w*b)|)*C ≤ D := by
  let k := fun v : ℝ × ℝ =>
    (|1-2*v.2-A*(v.2/max a v.1)^2| + |-N-2*v.1+2*A*(v.2/max a v.1)| + α + |-(2*v.1*v.2)|)*C
  have hn (v : ℝ × ℝ) : max a v.1 ≠ 0 := (ha.trans_le (le_max_left _ _)).ne'
  have hk : Continuous k := by dsimp only [k]; fun_prop (disch := exact hn _)
  have hrect : IsCompact (Icc a C ×ˢ Icc (-2*C) (2*C)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D,hD⟩ := hrect.bddAbove_image hk.continuousOn
  refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro w hw b hb
  have h := hD (mem_image_of_mem k (show (w,b) ∈ Icc a C ×ˢ Icc (-2*C) (2*C) from ⟨hw,hb⟩))
  simpa only [k,max_eq_right hw.1] using h.trans (le_max_right 1 D)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The pointwise upper bound for the actual signed test, its mixed gradient
and negative quotient square. One pair of representatives for the top and
lower trace works for all regularizations. -/
def SignedExteriorCoreAt (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M) {b : Fin 3 → TangentSpace 𝓘(ℝ, E) x}
    (G : PotentialSynchronousFrameAt g f x b) (μ : Fin 3 → ℝ) (N A α D : ℝ) : Prop :=
  let H := horizontalHodgeSectionalMatrix g G.horizontal
  let w := fun y => Matrix.trace (H y * topLineProjection (H y))
  let K := ∑ i, ∑ j ∈ Finset.univ.erase (0:Fin 3),
    (mvfderiv 𝓘(ℝ, E) (fun y => H y j 0) x (signedDifferentiationFrame g hdim x i x))^2 / (μ 0-μ j)
  ∃ (W B : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hW : ∀ y, 0 < W y),
    (W : M → ℝ) =ᶠ[𝓝 x] w ∧ (B : M → ℝ) =ᶠ[𝓝 x] (fun y => (H y).trace-w y) ∧
    ∀ ε : ℝ, 0 < ε → ∃ v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (v : M → ℝ) =ᶠ[𝓝 x] (fun y => regularizedLowerBlockGap ε (H y)) ∧
      let Z := gradFun g B x - (B x/W x) • gradFun g W x
      calibrationOperator g f (signedCoreTest W B v (fun y => (hW y).ne') N A α) x ≤
        signedCorePolynomial (W x) (B x) (μ 2-μ 1) K N A α
          (g.inner x (gradFun g W x) (gradFun g B x)) (g.inner x Z Z) +
          D*(signedBandError (f x)+ε)

/-- The manuscript display (signed-core) for the original shrinker, with a single
constant for all points, unit gauges produced there and regularizations, after the
parameters N, A and nonnegative α are fixed. -/
theorem original_signed_core_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) (hPDE : AmbientSolitonCurvatureEquation g f)
    (N A α : ℝ) (hα : 0 ≤ α) :
    ∃ F D a δ : ℝ, 11 ≤ F ∧ 0 < D ∧ 0 < a ∧ 0 < δ ∧
      ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ)
        (G : PotentialSynchronousFrameAt g f x (fun i => b i.succ)),
        b 0 = potentialUnitNormal g f x ∧ (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ ∧
        μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 ∧ a ≤ μ 0 ∧
        (|μ 1| < δ → |μ 2| < δ → SignedExteriorCoreAt g f hdim x G μ N A α D) := by
  obtain ⟨F,C,a,δ,hF,hC,ha,hδ,hsys⟩ := original_signed_eigen_system_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude hPDE
  obtain ⟨D,hD,hcoeff⟩ := exists_signed_core_error_constant ha C N A α
  refine ⟨F,D,a,δ,hF,hD,ha,hδ,?_⟩
  intro x hx hS
  obtain ⟨b,μ,G,hb,hON,hdiag,hu,hz,haw,hμ,htr,hpatch⟩ := hsys x hx hS
  refine ⟨b,μ,G,hb,hON,hdiag,hu,hz,haw,?_⟩
  intro h1 h2
  obtain ⟨h1',h2',hrows,_,_,hregrow⟩ := hpatch h1 h2
  obtain ⟨W,B,hW,hw,hl,hwrow,hbrow,_⟩ := hrows
  let H := horizontalHodgeSectionalMatrix g G.horizontal
  let K := ∑ i, ∑ j ∈ Finset.univ.erase (0:Fin 3),
    (mvfderiv 𝓘(ℝ, E) (fun y => H y j 0) x (signedDifferentiationFrame g hdim x i x))^2 / (μ 0-μ j)
  let ef := signedBandError (f x)
  let c := μ 2-μ 1
  have hef : 0 ≤ ef := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hd : H x = Matrix.diagonal μ := by
    change pointwiseHorizontalHodgeMatrix g x (fun i => G.horizontal i x) = _
    simpa only [G.horizontal_center] using hdiag
  have hgap (j : Fin 3) (hj : j ≠ 0) : μ j < μ 0 := by
    fin_cases j
    · exact (hj rfl).elim
    · change μ 1 < μ 0
      linarith only [ha,h1']
    · change μ 2 < μ 0
      linarith only [ha,h2']
  have hwx : W x = μ 0 := by
    have h := hw.eq_of_nhds
    change W x = Matrix.trace (H x * topLineProjection (H x)) at h
    rw [h,hd,topLineProjection_diagonal_simple_top μ 0 hgap,Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal,Fin.sum_univ_three]
    simp
  have hbx : B x = μ 1+μ 2 := by
    have h := hl.eq_of_nhds
    have ht : Matrix.trace (H x * topLineProjection (H x)) = μ 0 :=
      hw.eq_of_nhds.symm.trans hwx
    change B x = (H x).trace - Matrix.trace (H x * topLineProjection (H x)) at h
    rw [ht,hd,Matrix.trace_diagonal,Fin.sum_univ_three] at h
    linarith only [h]
  rw [← hwx, ← hbx] at htr
  have htop : W x ∈ Icc a C := ⟨hwx ▸ haw, hwx ▸ (le_abs_self _).trans (hμ 0)⟩
  have hbt : B x ∈ Icc (-2*C) (2*C) := by
    rw [hbx]
    have h1b := abs_le.mp (hμ 1)
    have h2b := abs_le.mp (hμ 2)
    constructor <;> linarith
  have hcoeffx := hcoeff _ htop _ hbt
  refine ⟨W,B,hW,hw,hl,?_⟩
  intro ε hε
  obtain ⟨v, hv, hvrow⟩ := hregrow ε hε
  have hlist : μ = ![μ 0,μ 1,μ 2] := by funext j; fin_cases j <;> rfl
  have hc : c ≤ v x := by
    rw [hv.eq_of_nhds]
    change c ≤ regularizedLowerBlockGap ε (H x)
    unfold regularizedLowerBlockGap
    rw [hd, hlist, lowerBlockSquaredGap_diagonal_of_lt (hgap 1 (by decide)) (hgap 2 (by decide))]
    exact Real.le_sqrt_of_sq_le (by dsimp only [c]; nlinarith [sq_nonneg ε])
  have hqc : calibrationOperator g f v x ≤ -4*W x*c+2*K+C*(ef+ε) := by
    change _ ≤ -4*μ 0*v x+2*K+C*(ef+ε) at hvrow
    rw [← hwx] at hvrow
    exact hvrow.trans (by nlinarith only [mul_nonneg (hW x).le (sub_nonneg.mpr hc)])
  change |calibrationOperator g f W x - (((μ 1+μ 2)^2-c^2)/2-2*μ 0*(μ 1+μ 2)-2*K)| ≤ C*ef at hwrow
  change |calibrationOperator g f B x - (-(μ 1+μ 2)^2+c^2+2*K)| ≤ C*ef at hbrow
  rw [← hwx, ← hbx] at hwrow
  rw [← hbx] at hbrow
  have hcT := signedCoreTest_operator_le g f W B v (fun y => (hW y).ne') x
    (N := N) (A := A) hα hwrow hbrow hqc htr
  refine ⟨v,hv,hcT.trans ?_⟩
  let P := |1-2*B x-A*(B x/W x)^2|
  let L := |-N-2*W x+2*A*(B x/W x)|
  let Z := |-(2*W x*B x)|
  have hmain := mul_le_mul_of_nonneg_right hcoeffx (add_nonneg hef hε.le)
  have hrem : 0 ≤ (P+L+Z)*C*ε := by
    dsimp only [P,L,Z]
    positivity
  change (P+L+α+Z)*C*(ef+ε) ≤ D*(ef+ε) at hmain
  change _+P*(C*ef)+L*(C*ef)+α*(C*(ef+ε))+Z*(C*ef) ≤ _+D*(ef+ε)
  linarith only [hmain,hrem]

end RicciFlow.VolumeDichotomy
