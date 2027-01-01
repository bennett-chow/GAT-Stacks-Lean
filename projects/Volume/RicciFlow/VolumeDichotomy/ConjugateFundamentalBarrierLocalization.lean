/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierPotential
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierProfile
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierComparison
import RicciFlow.Analysis.Parabolic.HeatResidualComposition

/-! # Proper caloric localization of forward solutions -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A function bounded above by a negative multiple of the proper potential
has a common compact support after taking an exact-zero positive part. -/
theorem conjugateBarrierPositivePart_uniform_support [NeZero (Module.finrank ℝ E)]
    (hn : normalizedGradientRicciSoliton g f) {Q a h η C δ : ℝ}
    (hQ : 0 < Q) (hh : h < Q) (hη : 0 < η) (hC : 0 ≤ C)
    {φ : ℝ → ℝ} (hφ : ConjugateBarrierPositivePart δ φ) (z : ℝ → M → ℝ)
    (hz : ∀ t ∈ Icc a h, ∀ x, z t x ≤ C - η * scalarCanonicalPotential hn (t / Q) x) :
    ∃ K : Set M, IsCompact K ∧ ∀ t ∈ Icc a h,
      Function.support (fun x => φ (z t x)) ⊆ K := by
  obtain ⟨χ,D,hχ,hD,hunit,hone,hzero,hdχ⟩ := exists_potential_cutoff_profile
  let R := C/η+1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨K,hK,hsupp⟩ := regularitySpatialCutoff_uniform_support hn hQ hh hR hzero
  refine ⟨K,hK,?_⟩
  intro t ht x hx
  have hpos : 0 < z t x := by
    by_contra! hh
    exact hx (hφ.left_zero _ hh)
  have hF : scalarCanonicalPotential hn (t/Q) x ≤ R := by
    have hh := hz t ht x
    dsimp [R]
    have hdiv := (lt_div_iff₀ hη).mpr (by nlinarith :
      scalarCanonicalPotential hn (t/Q) x*η < C)
    linarith
  apply hsupp t ht.2
  change χ (scalarCanonicalPotential hn (t/Q) x/R) ≠ 0
  rw [hone _ ((div_le_one hR).mpr hF)]
  exact one_ne_zero

omit [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M]
  [ConnectedSpace M] in
/-- Convex scalar composition of a genuine caloric function is a subsolution.
The derivative and energy are the native time derivative and metric energy. -/
theorem ConjugateBarrierPositivePart.heat_residual_nonpos
    {δ : ℝ} {φ : ℝ → ℝ} (hφ : ConjugateBarrierPositivePart δ φ)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (z : ℝ → M → ℝ)
    {t : ℝ} (hz : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (z t))
    (hheat : ∀ x, HasDerivAt (fun s => z s x)
      (laplacian (LeviCivita (G t)) (G t) (z t) x) t) (x : M) :
    deriv (fun s => φ (z s x)) t -
      laplacian (LeviCivita (G t)) (G t) (fun y => φ (z t y)) x ≤ 0 := by
  rw [RicciFlow.Analysis.Parabolic.heat_residual_comp (G t) z
    (hφ.smooth.of_le (by simp)) x (hz.of_le (by simp)) (hheat x).differentiableAt,
    (hheat x).deriv,sub_self,mul_zero,zero_sub]
  exact neg_nonpos.mpr (mul_nonneg (hφ.second_nonneg _) (normGradSqFun_nonneg _ _ _))

/-- Proper localization yields compact subsolution duality without assuming
any global mass or moment bound for the competing fundamental density. -/
theorem IsConjugateFundamentalDensity.proper_localized_pairing
    [NeZero (Module.finrank ℝ E)] (hn : normalizedGradientRicciSoliton g f)
    {Q a l h η C δ : ℝ} (hQ : 0 < Q) (hh : h < Q) (hη : 0 < η) (hC : 0 ≤ C)
    {p : M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l h p k)
    (hla : l < a) (hah : a < h)
    (hflow : IsRicciFlowOn (localSignScaledMetric hn Q hQ) (Icc a h))
    {φ : ℝ → ℝ} (hφ : ConjugateBarrierPositivePart δ φ) (z : ℝ → M → ℝ)
    (hz : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry z) (Icc a h ×ˢ (univ : Set M)))
    (hbound : ∀ t ∈ Icc a h, ∀ x,
      z t x ≤ C - η * scalarCanonicalPotential hn (t / Q) x)
    (hheat : ∀ t ∈ Ioo a h, ∀ x, HasDerivAt (fun s => z s x)
      (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
        (localSignScaledMetric hn Q hQ t) (z t) x) t) :
    φ (z h p) ≤ ∫ x, φ (z a x)*k a x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ a) := by
  obtain ⟨K,hK,hsupp⟩ := conjugateBarrierPositivePart_uniform_support hn hQ hh hη hC
    hφ z hbound
  apply H.compact_subsolution_pairing_comparison hla hah hflow (fun t x => φ (z t x))
    (hφ.smooth.contMDiff.comp_contMDiffOn hz) hK
    (fun t ht x hx => by by_contra hn; exact hx (hsupp t ht hn))
  intro t ht x
  have hslice : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (z t) := by
    apply contMDiffOn_univ.mp
    exact hz.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun y _ => ⟨⟨ht.1.le,ht.2.le⟩,mem_univ y⟩)
  exact hφ.heat_residual_nonpos _ z hslice (hheat t ht) x

end RicciFlow.VolumeDichotomy
