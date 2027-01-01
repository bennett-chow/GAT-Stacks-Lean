import RicciFlow.VolumeDichotomy.SignedAmbientReactionAlgebra

/-! # The ambient soliton curvature reaction in a principal horizontal frame -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

/-- Restriction of all four tensor slots to the last three basis vectors. -/
def horizontalArray (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j k l : Fin 3) := R i.succ j.succ k.succ l.succ

private theorem B_horizontal_error (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) {ε : ℝ}
    (hR : ∀ i p j q, p = 0 ∨ q = 0 → |R i p j q| ≤ ε) (i j k l : Fin 3) :
    |solitonCurvatureB R i.succ j.succ k.succ l.succ - solitonCurvatureB (horizontalArray R)
      i j k l| ≤ 7 * ε^2 := by
  let Q := fun (p q : Fin 4) => R i.succ p j.succ q * R k.succ p l.succ q
  have hε := (abs_nonneg _).trans (hR i.succ 0 j.succ 0 (Or.inl rfl))
  have hb (p q : Fin 4) (hz : p = 0 ∨ q = 0) : |Q p q| ≤ ε^2 := by
    dsimp only [Q]
    rw [abs_mul, sq]
    exact mul_le_mul (hR _ _ _ _ hz) (hR _ _ _ _ hz) (abs_nonneg _) hε
  have he : solitonCurvatureB R i.succ j.succ k.succ l.succ -
      solitonCurvatureB (horizontalArray R) i j k l =
        -((∑ q, Q 0 q) + ∑ p : Fin 3, Q p.succ 0) := by
    unfold solitonCurvatureB horizontalArray
    change -(∑ p, ∑ q, Q p q) - -(∑ p : Fin 3, ∑ q : Fin 3, Q p.succ q.succ) = _
    rw [Fin.sum_univ_succ (fun p => ∑ q, Q p q)]
    simp_rw [Fin.sum_univ_succ (fun q => Q (Fin.succ _) q), Finset.sum_add_distrib]
    ring
  rw [he, abs_neg]
  have h₄ := (Finset.abs_sum_le_sum_abs (fun q : Fin 4 => Q 0 q) Finset.univ).trans
    (Finset.sum_le_sum fun q _ => hb 0 q (Or.inl rfl))
  have h₃ := (Finset.abs_sum_le_sum_abs (fun p : Fin 3 => Q p.succ 0) Finset.univ).trans
    (Finset.sum_le_sum fun p _ => hb p.succ 0 (Or.inr rfl))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₃ h₄
  norm_num at h₃ h₄
  exact (abs_add_le _ _).trans (by linarith)

/-- Removing contractions through the normal direction costs a quadratic radial error
in the ambient curvature reaction. Both factors of each discarded summand are radial. -/
theorem ambient_reaction_horizontal_error (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) {ε : ℝ}
    (hR : ∀ i p j q, p = 0 ∨ q = 0 → |R i p j q| ≤ ε) (i j k l : Fin 3) :
    |solitonCurvatureReaction R i.succ j.succ k.succ l.succ -
      solitonCurvatureReaction (horizontalArray R) i j k l| ≤ 56 * ε^2 := by
  have h₁ := abs_le.mp (B_horizontal_error R hR i j k l)
  have h₂ := abs_le.mp (B_horizontal_error R hR i j l k)
  have h₃ := abs_le.mp (B_horizontal_error R hR i k j l)
  have h₄ := abs_le.mp (B_horizontal_error R hR i l j k)
  unfold solitonCurvatureReaction
  exact abs_le.mpr ⟨by linarith, by linarith⟩

section Band
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Four-dimensional ambient soliton tensor equation, in every orthonormal frame.
GSM 235, Chapter 4 (4.114), and MSM 293, Chapter 1, `eq:LaplacefOfRiemann`.
This literature input concerns the full Riemann tensor of the normalized shrinker. -/
def AmbientSolitonCurvatureEquation (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : Prop :=
  ∀ (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)),
    (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
    let R := fun i j k l => metricRm04 g x ![b i,b j,b k,b l]
    ∀ i j k l, -(weightedRoughLaplacian0S g f (metricRm04 g) x ![b i,b j,b k,b l]) =
      solitonCurvatureReaction R i j k l - R i j k l

/-- In a principal horizontal three-frame the ambient drift reaction differs from the
three-dimensional reaction by O(e_f²). The remaining differential projection terms
are treated separately. -/
theorem original_ambient_horizontal_reaction_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hPDE : AmbientSolitonCurvatureEquation g f) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x),
      (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
      b 0 = potentialUnitNormal g f x → ∀ μ : Fin 3 → ℝ,
      pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ →
      ∀ t : Fin 3, let (i,j) := horizontalHodgePair t
        |-(weightedRoughLaplacian0S g f (metricRm04 g) x
          ![b i.succ,b j.succ,b j.succ,b i.succ]) - (2*(μ t^2 + μ i*μ j) - μ t)| ≤
            C * signedBandError (f x)^2 := by
  obtain ⟨F,K,hF,hK,hRad⟩ := original_radial_bounds_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨F, 56*K^2, hF, by positivity, ?_⟩
  intro x hx hs b hON hν μ hdiag t
  let R := fun i j k l => metricRm04 g x ![b i,b j,b k,b l]
  have unit (j : Fin 4) : g.inner x (b j) (b j) = 1 := by simpa only [ite_true] using hON j j
  have hgeom := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have hstd (i j k l : Fin 4) :
      tensor04StandardAt (metricRm04At g x) (b i) (b j) (b k) (b l) = R i j k l := by
    dsimp [R]; rw [metricRm04_apply]; rfl
  have hF' (i j k l : Fin 4) : R i j k l = - R j i k l := by
    simpa only [hstd] using hgeom.anti_first (b i) (b j) (b k) (b l)
  have hL (i j k l : Fin 4) : R i j k l = - R i j l k := by
    simpa only [hstd] using hgeom.anti_last (b i) (b j) (b k) (b l)
  have hP (i j k l : Fin 4) : R i j k l = R k l i j := by
    simpa only [hstd] using hgeom.pair_swap (b i) (b j) (b k) (b l)
  have hRad' (i j k : Fin 4) : |R i j k 0| ≤ K*signedBandError (f x) := by
    simpa only [R,hν] using (hRad x hx hs (b i) (b j) (b k) (unit i) (unit j) (unit k)).1
  have hbound (i p j q : Fin 4) (hz : p = 0 ∨ q = 0) :
      |R i p j q| ≤ K*signedBandError (f x) := by
    rcases hz with rfl | rfl
    · rw [hP]; exact hRad' _ _ _
    · exact hRad' _ _ _
  have hd (a c : Fin 3) :
      horizontalArray R (horizontalHodgePair a).1 (horizontalHodgePair a).2
        (horizontalHodgePair c).2 (horizontalHodgePair c).1 = if a = c then μ a else 0 := by
    have he := congrFun (congrFun hdiag a) c
    simpa only [Matrix.diagonal_apply,pointwiseHorizontalHodgeMatrix,horizontalArray,R] using he
  let i := (horizontalHodgePair t).1
  let j := (horizontalHodgePair t).2
  have hmain := horizontal_principal_curvature_reaction (horizontalArray R) μ
    (fun a c d e => hF' a.succ c.succ d.succ e.succ)
    (fun a c d e => hL a.succ c.succ d.succ e.succ) hd t
  have hDiag : R i.succ j.succ j.succ i.succ = μ t := by
    simpa only [ite_true,horizontalArray,i,j] using hd t t
  change solitonCurvatureReaction (horizontalArray R) i j j i = 2*(μ t^2+μ i*μ j) at hmain
  change |-_ - (2*(μ t^2+μ i*μ j)-μ t)| ≤ _
  rw [hPDE x b hON]
  change |solitonCurvatureReaction R i.succ j.succ j.succ i.succ - R i.succ j.succ j.succ i.succ -
    (2*(μ t^2+μ i*μ j)-μ t)| ≤ _
  rw [hDiag, ← hmain, sub_sub_sub_cancel_right]
  exact (ambient_reaction_horizontal_error R hbound i j j i).trans_eq (by ring)

end Band
end RicciFlow.VolumeDichotomy
