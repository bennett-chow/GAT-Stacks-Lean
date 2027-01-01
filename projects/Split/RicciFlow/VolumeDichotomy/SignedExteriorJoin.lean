/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorJoiningData
import RicciFlow.VolumeDichotomy.SignedJoiningRegion
import RicciFlow.VolumeDichotomy.SignedLowerBlockInvariant

/-! # Joining the two actual curvature weights on the exterior collar -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem joined_correction_size {a b N q δ ρ : ℝ} (ha : 0 < a) (ha' : a ≤ 5 / 2)
    (hN : 0 < N) (hδ : 0 < δ) (hρ : N * δ = ρ) (hb : -δ ≤ b)
    (hq : q - (ρ - N * b / a) ≤ ρ / 4) {J : ℝ → ℝ} (hJ : 0 ≤ J q ∧ J q ≤ max q 0 + ρ / 4) :
    0 ≤ a*J q ∧ a*J q ≤ 5*ρ := by
  have hρ' : 0 ≤ ρ := hρ ▸ (mul_pos hN hδ).le
  refine ⟨mul_nonneg ha.le hJ.1,?_⟩
  have hmult := mul_le_mul_of_nonneg_left hJ.2 ha.le
  have hcoeff := mul_le_mul_of_nonneg_right ha' hρ'
  by_cases hz : 0 ≤ q
  · rw [max_eq_left hz] at hmult
    have hq' : q + N*b/a ≤ 5*ρ/4 := by linarith only [hq]
    have hh := mul_le_mul_of_nonneg_right hq' ha.le
    rw [add_mul,div_mul_cancel₀ _ ha.ne'] at hh
    have hl := mul_le_mul_of_nonneg_left hb hN.le
    nlinarith only [hmult,hcoeff,hh,hl,hρ,hρ']
  · rw [max_eq_right (le_of_not_ge hz)] at hmult
    linarith only [hmult,hcoeff,hρ']

/-- Uniformly for A growing at most linearly in N and all regularizers 0<ε≤δ,
the signed and scalar choices agree on the collar, the smooth maximum differs
from its scalar branch by at most 5ρ, and the lower trace has a positive margin
in the switching region. Here ρ=Nδ≤1 includes the manuscript scales. -/
theorem original_signed_join_collar_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ δ : ℝ, 0 < δ → N*δ ≤ 1 →
      ∃ F : ℝ, 11 ≤ F ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∃ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
        v 0 = potentialUnitNormal g f x ∧
        (∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal μ ∧
        μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 ∧
        let a := metricScalarAt g x / 2
        let w := μ 0
        let b := μ 1+μ 2
        let ρ := N*δ
        b/w ≤ 4*δ → ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ A : ℝ, 0 ≤ A → A ≤ K*N →
        let c := regularizedLowerBlockGap ε (pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ))
        let q := (w-(N+2*w)*b+A*b^2/w+α*c)/a-(1-ρ)
        μ 2 < μ 0 ∧ (q ≤ ρ/4 → a*δ/2 ≤ b) ∧
        ∀ J : ℝ → ℝ, (∀ s ≤ -(ρ/4), J s = 0) → (∀ s, 0 ≤ J s ∧ J s ≤ max s 0+ρ/4) →
          (3*δ ≤ b/w → (1-ρ)*a+a*J q = (1-ρ)*a) ∧ 0 ≤ a*J q ∧ a*J q ≤ 5*ρ := by
  obtain ⟨m,hm,hdata⟩ := original_signed_join_spectral_data_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  obtain ⟨C,hC,herr⟩ := signed_join_ratio_error (W := 5) (D := 22) (α := α)
    hm (by norm_num) (by norm_num) hK
  refine ⟨max 1 (max (100/m) (4*C)),le_max_left _ _,?_⟩
  intro N hN δ hδ hscale
  have hN1 := (le_max_left _ _).trans hN
  have hNpos : 0 < N := zero_lt_one.trans_le hN1
  have hNbig : 100/m ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hCbig : 4*C ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hδ1 : δ ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_right hN1 hδ.le,hscale]
  have hsmall : 100*δ ≤ m := by
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mp hNbig) hδ.le
    have h₂ := mul_le_mul_of_nonneg_right hscale hm.le
    linarith only [h₁,h₂]
  obtain ⟨F,hF,hgeom⟩ := hdata δ hδ hδ1
  refine ⟨F,hF,?_⟩
  intro x hx hS
  obtain ⟨v,μ,hv,hON,hd,hu,hz,ha,hw,hw5,htr,hbl,hc⟩ := hgeom x hx hS
  refine ⟨v,μ,hv,hON,hd,hu,hz,?_⟩
  intro a w b ρ hr ε hε hεδ A hA hAK c q
  have hwpos : 0 < w := hm.trans_le hw
  have hapos : 0 < a := hm.trans_le ha
  have hbu : b ≤ 20*δ := by
    have hh := (div_le_iff₀ hwpos).mp hr
    nlinarith only [hh,mul_le_mul_of_nonneg_right hw5 hδ.le]
  have hzw : μ 2 < μ 0 := by
    change μ 2 < w
    change μ 2-μ 1 < b+δ at hc
    dsimp only [b] at hbu hc
    linarith only [hc,hbu,hsmall,hw,hm]
  have hlist : μ = ![μ 0,μ 1,μ 2] := by funext i; fin_cases i <;> rfl
  have hgap : c = Real.sqrt ((μ 2-μ 1)^2+ε^2) := by
    dsimp only [c,regularizedLowerBlockGap]
    rw [hd,hlist,lowerBlockSquaredGap_diagonal_of_lt (hu.trans_lt hzw) hzw]
    rfl
  have habs : |c| ≤ 22*δ := by
    rw [hgap,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_le_iff).mpr
    have hgap' : 0 ≤ μ 2-μ 1 := sub_nonneg.mpr hu
    have hgu : μ 2-μ 1 ≤ 21*δ := by linarith only [hc,hbu]
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_self_le_mul_self hgap' hgu,mul_self_le_mul_self hε.le hεδ,sq_nonneg δ]
  have heb := herr a w b c N A δ ρ ha hw hw5 hA hAK hδ.le hscale
    (abs_le.mpr ⟨by linarith only [hbl,hδ],by linarith only [hbu,hδ]⟩) habs htr
  have he : |q-(ρ-N*b/a)| ≤ ρ/4 :=
    heb.trans (by dsimp only [ρ]; linarith only [mul_le_mul_of_nonneg_right hCbig hδ.le])
  change |a - (w + b)| ≤ δ at htr
  change m ≤ w at hw
  have haw : a ≤ 3*w/2 := by linarith only [(abs_le.mp htr).2,hbu,hsmall,hw,hδ]
  have hpair := signed_join_collar_and_transition hNpos hδ.le rfl hapos haw he
  refine ⟨hzw,hpair.2,?_⟩
  intro J hleft hJ
  refine ⟨?_,joined_correction_size hapos (by dsimp only [a]; linarith) hNpos hδ rfl
    hbl.le (abs_le.mp he).2 (hJ q)⟩
  intro hj
  rw [hleft q (hpair.1 ((le_div_iff₀ hwpos).mp hj)),mul_zero,add_zero]

end RicciFlow.VolumeDichotomy
