/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.DenseFourierHeatCoordinate
import RicciFlow.VolumeDichotomy.LineCoordinateFourierElliptic
import RicciFlow.VolumeDichotomy.CommonHarmonicUnitNormal

/-! # Dense good slices and genuine Fourier heat equations produce a common normal -/
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Once the actual coordinate is stationary, the classical cosine heat
equations recover harmonicity and unit gradient at every time, including times
not originally known to have good complete slices. -/
theorem harmonic_unit_of_static_classical_fourier_heat
    (g : ℝ → SmoothRiemannianMetric I M) (b : C^∞⟮I, M; ℝ⟯) {l u : ℝ}
    (hheat : ∀ a c, c ∈ Ioo l u → ∀ d, d ∈ Ioo l u → ∀ hcd : c ≤ d,
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g)
        (fun r x => Real.exp (-r) * Real.cos (b x - a)))
    {t : ℝ} (ht : t ∈ Ioo l u) (x : M) :
    laplacian (LeviCivita (g t)) (g t) b x = 0 ∧
      (g t).inner x (gradientFun (g t) b x) (gradientFun (g t) b x) = 1 := by
  apply harmonic_unit_of_cos_eigenfunctions (g t) b x
  intro a
  let c := (l+t)/2
  let d := (t+u)/2
  have hc : c ∈ Ioo l u := by dsimp [c]; constructor <;> linarith [ht.1,ht.2]
  have hd : d ∈ Ioo l u := by dsimp [d]; constructor <;> linarith [ht.1,ht.2]
  have hcd : c ≤ d := by dsimp [c,d]; linarith [ht.1,ht.2]
  have hreg : t ∈ (RealTimeInterval.closed c d hcd).regular := by
    change c < t ∧ t < d
    dsimp [c,d]
    constructor <;> linarith [ht.1,ht.2]
  have he := (hheat a c hc d hd hcd).equation t hreg x
  simp only [zero_mul,add_zero,laplacianAt_leviCivitaFamily] at he
  have hnice : HasDerivAt (fun r : ℝ => Real.exp (-r) * Real.cos (b x-a))
      (-Real.exp (-t) * Real.cos (b x-a)) t := by
    have hh := (hasDerivAt_id t).neg.exp.mul_const (Real.cos (b x-a))
    change HasDerivAt (fun r : ℝ => Real.exp (-r) * Real.cos (b x-a))
      (Real.exp (-t) * (-1) * Real.cos (b x-a)) t at hh
    convert hh using 1; ring
  have hderiv := he.unique hnice
  have hcos : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.cos (b y-a)) :=
    Real.contDiff_cos.contMDiff.comp (b.contMDiff.sub contMDiff_const)
  have hscaled := laplacian_const_smul (LeviCivita (g t)) (g t) (Real.exp (-t))
    (hcos.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt (g t) (hcos x)).mdifferentiableAt (by simp))
  change laplacian (LeviCivita (g t)) (g t)
    (Real.exp (-t) • fun y => Real.cos (b y-a)) x = _ at hderiv
  rw [hscaled] at hderiv
  apply mul_left_cancel₀ (ne_of_gt (Real.exp_pos (-t)))
  exact hderiv.trans (by ring)

/-- The full local common-normal reduction uses only actual native Ricci flow,
nonnegative Ricci curvature, the genuine classical bounded Fourier heat flows,
and spatial coordinate geometry on dense good times. No smoothness of the
coordinate at the remaining times and no common normal are premises. -/
theorem exists_common_parallel_normal_of_dense_fourier_heat
    {g : ℝ → SmoothRiemannianMetric I M} {l u : ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g (Ioo l u)) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo l u)
    (hRic : ∀ t ∈ Ioo l u, ∀ x : M, ∀ v : TangentSpace I x,
      0 ≤ ricciTensor (g t) x v v)
    (b : ℝ → M → ℝ) {G : Set ℝ} (hG : G ⊆ Ioo l u) (hdense : Ioo l u ⊆ closure G)
    (s₀ : ℝ) (hs₀ : s₀ ∈ G)
    (hsmooth : ∀ r ∈ G, ContMDiff I 𝓘(ℝ, ℝ) ∞ (b r))
    (hlap : ∀ r ∈ G, ∀ x, laplacian (LeviCivita (g r)) (g r) (b r) x = 0)
    (hunit : ∀ r ∈ G, ∀ x,
      (g r).inner x (gradientFun (g r) (b r) x) (gradientFun (g r) (b r) x) = 1)
    (hheat : ∀ k a c, c ∈ Ioo l u → ∀ d, d ∈ Ioo l u → ∀ hcd : c ≤ d,
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g)
        (fun r x => Real.exp (-k ^ 2 * r) * Real.cos (k * (b r x-a)))) :
    ∃ (B : C^∞⟮I, M; ℝ⟯) (V : Cₛ^∞⟮I; E, TangentSpace I⟯),
      (∀ r ∈ Ioo l u, ∀ x, b r x = B x) ∧
      (∀ x, (g t₀).inner x (V x) (V x) = 1) ∧
      (∀ r ∈ Ioo l u, ∀ x, (LeviCivita (g r)).toFun V x = 0) ∧
      (∀ r ∈ Ioo l u, ∀ x v, (g r).inner x (V x) v = (g t₀).inner x (V x) v) ∧
      ∀ r ∈ Ioo l u, ∀ x, V x = gradientFun (g r) B x := by
  let B : C^∞⟮I, M; ℝ⟯ := ⟨b s₀,hsmooth s₀ hs₀⟩
  have hstat (r : ℝ) (hr : r ∈ Ioo l u) (x : M) : b r x = B x :=
    (lineCoordinate_time_eq_of_dense_good_slices_and_classical_heat g b hG hdense
      hsmooth hlap hunit hheat (hG hs₀) hr x).symm
  have hBheat (a c : ℝ) (hc : c ∈ Ioo l u) (d : ℝ) (hd : d ∈ Ioo l u) (hcd : c ≤ d) :
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g)
        (fun r x => Real.exp (-r) * Real.cos (B x-a)) := by
    apply isHeatOn_congr_closed (hheat 1 a c hc d hd hcd)
    intro r hr
    have hrJ : r ∈ Ioo l u := ⟨lt_of_lt_of_le hc.1 hr.1,lt_of_le_of_lt hr.2 hd.2⟩
    funext x
    simp only [one_pow,neg_mul,one_mul,hstat r hrJ x]
  have hall (r : ℝ) (hr : r ∈ Ioo l u) (x : M) :=
    harmonic_unit_of_static_classical_fourier_heat g B hBheat hr x
  obtain ⟨V,hVunit,hVpar,hVdual,hVgrad⟩ :=
    exists_common_parallel_unit_normal_of_harmonic_unit_coordinate hg (convex_Ioo l u)
      hRic B t₀ ht₀ (fun r hr x => (hall r hr x).1) (fun r hr x => (hall r hr x).2)
  exact ⟨B,V,hstat,hVunit,hVpar,hVdual,hVgrad⟩
end RicciFlow.VolumeDichotomy
