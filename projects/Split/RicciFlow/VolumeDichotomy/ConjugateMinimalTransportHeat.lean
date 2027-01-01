/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateMinimalTransportCanonical
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierForward

/-! # Transporting the separate compact forward solver to every pole scale -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

omit [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- The scalar Laplacian transforms by the inverse metric scale under the
same spatial diffeomorphism used in the pole measure. -/
theorem laplacian_pullback_scale_for_heat
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) {a : ℝ} (ha : 0 < a)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) (x : M) :
    laplacian (LeviCivita (Diffeomorph.pullbackMetric (scaleMetric a ha q) Φ))
      (Diffeomorph.pullbackMetric (scaleMetric a ha q) Φ) (u ∘ Φ) x =
        a⁻¹*laplacian (LeviCivita q) q u (Φ x) := by
  have hg := (gradientFun_contMDiffAt q (hu.contMDiffAt (x := Φ x))).mdifferentiableAt
    (by simp)
  have hl := laplacian_pullbackCross (scaleMetric a ha q) Φ
    ((hu.contMDiffAt (x := Φ x)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
  have hconn : LeviCivita (scaleMetric a ha q) = LeviCivita q := lcConn_scaleMetric a ha q
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric,hconn,
    laplacian_scaleMetric a ha (LeviCivita q) q hg] at hl
  exact hl

/-- Base canonical forward solutions suffice for all original Q,h tests.
The input remains the separate actual forward-solver existence statement. -/
theorem bounded_forward_compact_solutions_canonical_transport
    (hn : normalizedGradientRicciSoliton g f)
    (hsolve : ∀ b < 0, HasBoundedForwardCompactSolutions
      (localSignScaledMetric hn 1 zero_lt_one) b 0)
    {Q l h : ℝ} (hQ : 0 < Q) (hh : h < Q) :
    HasBoundedForwardCompactSolutions (localSignScaledMetric hn Q hQ) l h := by
  intro a₀ ha₀ φ hφ hφc hφunit
  let a := Q-h
  have ha : 0 < a := sub_pos.mpr hh
  let Φ := canonicalPoleDiffeomorph hn (h/Q)
  let b := (a₀-h)/a
  have hb : b < 0 := div_neg_of_neg_of_pos (sub_neg.mpr ha₀.2) ha
  let ζ := φ ∘ Φ.symm
  have hζ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ζ := hφ.comp Φ.symm.contMDiff
  have hζc : HasCompactSupport ζ := hφc.comp_homeomorph Φ.symm.toHomeomorph
  obtain ⟨U,hUc,hUs,hUa,hUb,hUh⟩ := hsolve (b-1) (by linarith) b
    ⟨by linarith,hb⟩ ζ hζ hζc (fun y => hφunit (Φ.symm y))
  let V := fun t x => U ((t-h)/a) (Φ x)
  have hclosed : ∀ t ∈ Icc a₀ h, (t-h)/a ∈ Icc b 0 := by
    intro t ht
    constructor
    · exact div_le_div_of_nonneg_right (sub_le_sub_right ht.1 h) ha.le
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) ha.le
  have hopen : ∀ t ∈ Ioo a₀ h, (t-h)/a ∈ Ioo b 0 := by
    intro t ht
    constructor
    · exact div_lt_div_of_pos_right (sub_lt_sub_right ht.1 h) ha
    · exact div_neg_of_neg_of_pos (sub_neg.mpr ht.2) ha
  have hchange : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × M => ((z.1-h)/a,Φ z.2)) :=
    ((contMDiff_fst.sub contMDiff_const).div_const a).prodMk
      (Φ.contMDiff.comp contMDiff_snd)
  refine ⟨V,hUc.comp hchange.continuous.continuousOn
    (fun z hz => ⟨hclosed z.1 hz.1,mem_univ _⟩),
    hUs.comp hchange.contMDiffOn (fun z hz => ⟨hopen z.1 hz.1,mem_univ _⟩),?_,?_,?_⟩
  · funext x
    change U b (Φ x) = φ x
    rw [hUa]
    simp only [ζ,Function.comp_apply,Φ.symm_apply_apply]
  · intro t ht x
    exact hUb _ (hclosed t ht) (Φ x)
  · intro t ht x
    let τ := (t-h)/a
    have hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (U τ) := by
      apply contMDiffOn_univ.mp
      exact hUs.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
        (fun y _ => ⟨hopen t ht,mem_univ y⟩)
    have hd := (hUh τ (hopen t ht) (Φ x)).comp t
      (((hasDerivAt_id t).sub_const h).div_const a)
    have hL := laplacian_pullback_scale_for_heat
      (localSignScaledMetric hn 1 zero_lt_one τ) Φ ha hu x
    have hmetric := conjugateAffinePullbackMetric_canonical hn hQ hh ht.2
    convert hd using 1
    · rfl
    · rw [← hmetric]
      change laplacian (LeviCivita (Diffeomorph.pullbackMetric
        (scaleMetric a ha (localSignScaledMetric hn 1 zero_lt_one τ)) Φ))
        (Diffeomorph.pullbackMetric (scaleMetric a ha
          (localSignScaledMetric hn 1 zero_lt_one τ)) Φ) (U τ ∘ Φ) x = _
      rw [hL]
      ring

end RicciFlow.VolumeDichotomy
