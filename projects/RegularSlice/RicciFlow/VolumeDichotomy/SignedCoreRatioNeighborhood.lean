/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedIntrinsicCoreGerm
import RicciFlow.VolumeDichotomy.SignedActiveRatioReaction
import RicciFlow.VolumeDichotomy.SignedCoreOperator

/-! # Signed core estimates on a ratio band fixed before the parameters -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- On an intrinsic simple-top patch the eigenvalue equations imply the core estimate
for any parameters. Only the scalar coefficient bound varies with the parameters. -/
theorem signed_core_of_intrinsic_eigen_system
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) {x : M} {e : Fin 3 → TangentSpace 𝓘(ℝ, E) x}
    (G : PotentialSynchronousFrameAt g f x e) (hp : 0 < normGradSqFun g f x)
    (N A α C D : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α) :
    let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
    let w := μ 0
    let b := μ 1+μ 2
    μ 2 < w → |metricScalarAt g x-2*(w+b)| ≤ C*signedBandError (f x) →
    (|1-2*b-A*(b/w)^2| + |-N-2*w+2*A*(b/w)| + α + |-(2*w*b)|)*C ≤ D →
    SignedExteriorEigenSystemAt g f hdim x G μ C → SignedExteriorCoreAt g f hdim x G μ N A α D := by
  intro μ w b hgap htr hcoeff hsys
  obtain ⟨hrows,_,_,hregrow⟩ := hsys
  obtain ⟨W,B,hW,hw,hl,hwrow,hbrow,_⟩ := hrows
  have hg := (synchronous_signed_spectral_germs g f hdim G hp hgap).self_of_nhds
  have hwx : W x = w := hw.self_of_nhds.trans hg.1
  have hbx : B x = b := hl.self_of_nhds.trans hg.2.1
  let H := horizontalHodgeSectionalMatrix g G.horizontal
  let K := ∑ i, ∑ j ∈ Finset.univ.erase (0:Fin 3),
    (mvfderiv 𝓘(ℝ, E) (fun y => H y j 0) x (signedDifferentiationFrame g hdim x i x))^2 / (μ 0-μ j)
  let ef := signedBandError (f x)
  let c := μ 2-μ 1
  have hef : 0 ≤ ef := inv_nonneg.mpr (Real.sqrt_nonneg _)
  change |calibrationOperator g f W x - ((b^2-c^2)/2-2*w*b-2*K)| ≤ C*ef at hwrow
  change |calibrationOperator g f B x - (-b^2+c^2+2*K)| ≤ C*ef at hbrow
  rw [← hwx,← hbx] at htr hwrow hcoeff
  rw [← hbx] at hbrow
  refine ⟨W,B,hW,hw,hl,?_⟩
  intro ε hε
  obtain ⟨v,hv,hvrow⟩ := hregrow ε hε
  have hvx : v x = Real.sqrt (c^2+ε^2) := hv.self_of_nhds.trans (hg.2.2 ε)
  have hc : c ≤ v x := hvx ▸ Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg ε])
  have hqc : calibrationOperator g f v x ≤ -4*W x*c+2*K+C*(ef+ε) := by
    change _ ≤ -4*w*v x+2*K+C*(ef+ε) at hvrow
    rw [← hwx] at hvrow
    exact hvrow.trans (by nlinarith only [mul_nonneg (hW x).le (sub_nonneg.mpr hc)])
  have hcT := signedCoreTest_operator_le g f W B v (fun y => (hW y).ne') x
    (N := N) (A := A) hα hwrow hbrow hqc htr
  refine ⟨v,hv,hcT.trans ?_⟩
  let P := |1-2*B x-A*(B x/W x)^2|
  let L := |-N-2*W x+2*A*(B x/W x)|
  let Z := |-(2*W x*B x)|
  have hmain := mul_le_mul_of_nonneg_right hcoeff (add_nonneg hef hε.le)
  have hrem : 0 ≤ (P+L+Z)*C*ε := by dsimp only [P,L,Z]; positivity
  change (P+L+α+Z)*C*(ef+ε) ≤ D*(ef+ε) at hmain
  change _+P*(C*ef)+L*(C*ef)+α*(C*(ef+ε))+Z*(C*ef) ≤ _+D*(ef+ε)
  linarith only [hmain,hrem]

private theorem uniform_signed_ratio_coefficients {a : ℝ} (ha : 0 < a) (C : ℝ)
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

/-- The scale neighborhood applies to all later choices of N,A,α; in particular
δ may be tied to N by the joining ramp. Both lower eigenvalues automatically enter
the signed-core chart on the true inner ratio band. -/
theorem original_signed_core_on_inner_ratio_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) (hPDE : AmbientSolitonCurvatureEquation g f)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∀ N A α : ℝ, 0 ≤ α →
      ∃ F D : ℝ, 11 ≤ F ∧ 0 < D ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
        let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
        (μ 1+μ 2)/μ 0 ≤ 4*δ →
        ∃ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x))
          (G : PotentialSynchronousFrameAt g f x (fun i => v i.succ)),
          v 0 = potentialUnitNormal g f x ∧
          (∀ i j, g.inner x (v i) (v j) = if i=j then 1 else 0) ∧
          pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal μ ∧
          μ 2 < μ 0 ∧ SignedExteriorCoreAt g f hdim x G μ N A α D := by
  obtain ⟨Fs,C,a,γ,hFs,hC,ha,hγ,hgeom⟩ := original_signed_eigen_system_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hPDE
  obtain ⟨_,δ₁,_,hδ₁,hactive⟩ := original_signed_active_ratio_reaction_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  refine ⟨min δ₁ (γ/42),lt_min hδ₁ (by positivity),?_⟩
  intro δ hd N A α hα
  obtain ⟨Fr,_,hr⟩ := hactive δ ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  have hδ := hd.2.trans (min_le_right _ _)
  obtain ⟨D,hD,hcoeff⟩ := uniform_signed_ratio_coefficients ha C N A α
  refine ⟨max Fs Fr,D,hFs.trans (le_max_left _ _),hD,?_⟩
  intro x hf hs μ hratio
  have hF := (le_max_left _ _).trans hf
  obtain ⟨v,ν,G,hv,hON,hdg,hu,ho,hw,hcap,htr,hrow⟩ := hgeom x hF hs
  have he : μ = ν := signedPrincipalSpectrum_eq g x _ v ν hv hON hdg hu ho
  obtain ⟨_,h₁,h₂,_⟩ := hr x ((le_max_right _ _).trans hf) hs hratio
  change |μ 1| ≤ 21*δ at h₁
  change |μ 2| ≤ 21*δ at h₂
  rw [he] at h₁ h₂
  obtain ⟨_,hgap,hcore⟩ := hrow (by linarith only [h₁,hδ,hγ]) (by linarith only [h₂,hδ,hγ])
  have hg : ν 2 < ν 0 := by linarith only [ha,hgap]
  have hp : 0 < normGradSqFun g f x := by linarith only [hn.2.2 x,hFs,hF,hs]
  refine ⟨v,G,hv,hON,he ▸ hdg,he ▸ hg,?_⟩
  apply signed_core_of_intrinsic_eigen_system g f hdim G hp N A α C D hC.le hα
  · simpa only [show signedPrincipalSpectrum g x (potentialUnitNormal g f x) = ν from he] using hg
  · simpa only [show signedPrincipalSpectrum g x (potentialUnitNormal g f x) = ν from he] using htr
  · rw [show signedPrincipalSpectrum g x (potentialUnitNormal g f x) = ν from he]
    apply hcoeff _ ⟨hw,(le_abs_self _).trans (hcap 0)⟩
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp (hcap 1)
    obtain ⟨hz₁,hz₂⟩ := abs_le.mp (hcap 2)
    constructor <;> linarith
  · simpa only [show signedPrincipalSpectrum g x (potentialUnitNormal g f x) = ν from he]
      using hcore

end RicciFlow.VolumeDichotomy
