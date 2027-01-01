/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.LocalReadSubseqGlue
import DifferentialGeometry.Geometry.Metric.Basic

/-! # Limits of chart reads: local read convergence and isometric patches

Generic pieces of the preimage-limit step of Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, lines 5800–5838 (the points `(x'_i, t'_i) → x'_∞` within `𝒞`, l.5815),
with Bamler II, Theorem 9.31. Fix an atlas chart `e` of `N` and an open `U₀ ⊆ e.target`, and
write `O = e.source ∩ e⁻¹(U₀)`.

* `localReadConvergenceAt_of_chart_read`: if `Θ_j = e_Y ∘ F_j ∘ e` and `ι = e_Y ∘ F ∘ e` on `O`
  (eventually), with `F_j → F` in `C^∞` on compacta of `U₀` and `DF` injective, then `Θ_j → ι`
  through local reads at every point of `O` (`LocalReadConvergenceAt`). The chart change to an
  arbitrary atlas chart is a precomposition with a smooth transition
  (`MapCInfConvergenceOnCompacts.precomp`). `localReadConvergenceAt_of_chart_read_of_eq` allows
  `F_j : ℝⁿ → ℝᵈ` with `d = n`.
* `inner_eq_of_chart_read_isometry`: if `F` pulls the coordinate metric of `g_P` in a chart `c'`
  of `P` back to the coordinate metric of `g` in `e`, then `x ↦ c'⁻¹(F(e x))` pulls `g_P` back to
  `g` on `O` (chain rule and `symm_comp_deriv`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

/-- Local notation for `ℝⁿ` with its Euclidean structure. -/
local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

section LocalRead

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace 𝔼[n] N]
  [IsManifold (𝓡 n) ∞ N]

/-- **Chart reads converging in `C^∞` give local read convergence.** -/
theorem localReadConvergenceAt_of_chart_read {Y : Type*} {e : OpenPartialHomeomorph N 𝔼[n]}
    (he : e ∈ atlas 𝔼[n] N) {U₀ : Set 𝔼[n]} (hU₀ : IsOpen U₀)
    (eY : 𝔼[n] → Y) (Fs : ℕ → 𝔼[n] → 𝔼[n]) (F : 𝔼[n] → 𝔼[n])
    (hFs : ∀ k, ContDiffOn ℝ ∞ (Fs k) U₀) (hF : ContDiffOn ℝ ∞ F U₀)
    (hconv : MapCInfConvergenceOnCompacts U₀ Fs F)
    (hinj : ∀ z ∈ U₀, Function.Injective (fderiv ℝ F z))
    (Θ : ℕ → N → Y) (ι : N → Y)
    (hΘ : ∀ᶠ j in atTop, ∀ x ∈ e.source ∩ e ⁻¹' U₀, Θ j x = eY (Fs j (e x)))
    (hι : ∀ x ∈ e.source ∩ e ⁻¹' U₀, ι x = eY (F (e x))) :
    ∀ x ∈ e.source ∩ e ⁻¹' U₀, LocalReadConvergenceAt n Θ ι x := by
  intro x hx
  have hO : IsOpen (e.source ∩ e ⁻¹' U₀) := e.isOpen_inter_preimage hU₀
  have hem := IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) he
  have heS : ContMDiffOn (𝓡 n) 𝓘(ℝ, 𝔼[n]) ∞ e e.source := contMDiffOn_of_mem_maximalAtlas hem
  have hread : ∀ G : 𝔼[n] → 𝔼[n], ContDiffOn ℝ ∞ G U₀ →
      ContMDiffOn (𝓡 n) 𝓘(ℝ, 𝔼[n]) ∞ (fun x => G (e x)) (e.source ∩ e ⁻¹' U₀) :=
    fun G hG => (contMDiffOn_iff_contDiffOn.2 hG).comp (heS.mono inter_subset_left)
      fun _ hy => hy.2
  have hθ := hread F hF
  refine ⟨eY, e.source ∩ e ⁻¹' U₀, fun x => F (e x), fun j x => Fs j (e x), hO, hx, hθ, hι,
    ?_, ?_, fun c hc => ?_⟩
  · -- the differential is bijective
    have hz : e x ∈ U₀ := hx.2
    have hFd : DifferentiableAt ℝ F (e x) :=
      (hF.contDiffAt (hU₀.mem_nhds hz)).differentiableAt (by simp)
    have hed : MDifferentiableAt (𝓡 n) (𝓡 n) e x :=
      (mdifferentiable_of_mem_atlas he).mdifferentiableAt hx.1
    have hcomp : mfderiv (𝓡 n) 𝓘(ℝ, 𝔼[n]) (fun x => F (e x)) x =
        (mfderiv 𝓘(ℝ, 𝔼[n]) 𝓘(ℝ, 𝔼[n]) F (e x)).comp (mfderiv (𝓡 n) (𝓡 n) e x) :=
      mfderiv_comp x hFd.mdifferentiableAt hed
    have hbF : Function.Bijective (fderiv ℝ F (e x)) :=
      ⟨hinj _ hz, LinearMap.injective_iff_surjective.1 (hinj _ hz)⟩
    have hbF' : Function.Bijective (mfderiv 𝓘(ℝ, 𝔼[n]) 𝓘(ℝ, 𝔼[n]) F (e x)) := by
      rw [mfderiv_eq_fderiv]
      exact hbF
    rw [hcomp, ContinuousLinearMap.coe_comp]
    exact hbF'.comp ((mdifferentiable_of_mem_atlas he).mfderiv_bijective hx.1)
  · filter_upwards [hΘ] with j hj
    exact ⟨hread (Fs j) (hFs j), hj⟩
  · -- the chart change
    have hcm := IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) hc
    have hD : IsOpen (c.target ∩ c.symm ⁻¹' (e.source ∩ e ⁻¹' U₀)) :=
      c.isOpen_inter_preimage_symm hO
    have hτ : ContDiffOn ℝ ∞ (fun z => e (c.symm z))
        (c.target ∩ c.symm ⁻¹' (e.source ∩ e ⁻¹' U₀)) := by
      refine contMDiffOn_iff_contDiffOn.1 ?_
      exact heS.comp ((contMDiffOn_symm_of_mem_maximalAtlas hcm).mono inter_subset_left)
        fun _ hz => hz.2.1
    exact MapCInfConvergenceOnCompacts.precomp hD hU₀ hconv hτ (fun _ hz => hz.2.2) hFs hF

end LocalRead

/-- `localReadConvergenceAt_of_chart_read` for reads `F_j : ℝⁿ → ℝᵈ` with `d = n`. -/
theorem localReadConvergenceAt_of_chart_read_of_eq {n d : ℕ} (hd : d = n) {N : Type*}
    [TopologicalSpace N] [ChartedSpace 𝔼[n] N] [IsManifold (𝓡 n) ∞ N] {Y : Type*}
    {e : OpenPartialHomeomorph N 𝔼[n]} (he : e ∈ atlas 𝔼[n] N) {U₀ : Set 𝔼[n]}
    (hU₀ : IsOpen U₀) (eY : 𝔼[d] → Y) (Fs : ℕ → 𝔼[n] → 𝔼[d]) (F : 𝔼[n] → 𝔼[d])
    (hFs : ∀ k, ContDiffOn ℝ ∞ (Fs k) U₀) (hF : ContDiffOn ℝ ∞ F U₀)
    (hconv : MapCInfConvergenceOnCompacts U₀ Fs F)
    (hinj : ∀ z ∈ U₀, Function.Injective (fderiv ℝ F z))
    (Θ : ℕ → N → Y) (ι : N → Y)
    (hΘ : ∀ᶠ j in atTop, ∀ x ∈ e.source ∩ e ⁻¹' U₀, Θ j x = eY (Fs j (e x)))
    (hι : ∀ x ∈ e.source ∩ e ⁻¹' U₀, ι x = eY (F (e x))) :
    ∀ x ∈ e.source ∩ e ⁻¹' U₀, LocalReadConvergenceAt n Θ ι x := by
  subst hd
  exact localReadConvergenceAt_of_chart_read he hU₀ eY Fs F hFs hF hconv hinj Θ ι hΘ hι

section Isometry

variable {n d : ℕ} {N P : Type*} [TopologicalSpace N] [ChartedSpace 𝔼[n] N]
  [IsManifold (𝓡 n) ∞ N] [TopologicalSpace P] [ChartedSpace 𝔼[d] P] [IsManifold (𝓡 d) ∞ P]

/-- **An isometric chart read gives an isometric map.** If `F` pulls the coordinate metric of
`g_P` in the chart `c'` back to the coordinate metric of `g` in the chart `e` on `U₀`, then
`x ↦ c'⁻¹(F(e x))` pulls `g_P` back to `g` on `e.source ∩ e⁻¹(U₀)`. -/
theorem inner_eq_of_chart_read_isometry (g : SmoothRiemannianMetric (𝓡 n) N)
    (gP : SmoothRiemannianMetric (𝓡 d) P) {e : OpenPartialHomeomorph N 𝔼[n]}
    (he : e ∈ atlas 𝔼[n] N) {c' : OpenPartialHomeomorph P 𝔼[d]} (hc' : c' ∈ atlas 𝔼[d] P)
    {U₀ : Set 𝔼[n]} (hU₀ : IsOpen U₀) {F : 𝔼[n] → 𝔼[d]} (hF : ContDiffOn ℝ ∞ F U₀)
    (hFt : MapsTo F U₀ c'.target)
    (hiso : ∀ z ∈ U₀, ∀ u u' : 𝔼[n],
      g.inner (e.symm z) (mfderiv (𝓡 n) (𝓡 n) e.symm z u) (mfderiv (𝓡 n) (𝓡 n) e.symm z u') =
        gP.inner (c'.symm (F z)) (mfderiv (𝓡 d) (𝓡 d) c'.symm (F z) (fderiv ℝ F z u))
          (mfderiv (𝓡 d) (𝓡 d) c'.symm (F z) (fderiv ℝ F z u'))) :
    ∀ x ∈ e.source ∩ e ⁻¹' U₀, ∀ v v' : TangentSpace (𝓡 n) x,
      g.inner x v v' = gP.inner (c'.symm (F (e x)))
        (mfderiv (𝓡 n) (𝓡 d) (fun z => c'.symm (F (e z))) x v)
        (mfderiv (𝓡 n) (𝓡 d) (fun z => c'.symm (F (e z))) x v') := by
  intro x hx v v'
  have hz : e x ∈ U₀ := hx.2
  have hemd := mdifferentiable_of_mem_atlas (I := 𝓡 n) he
  have hFd : DifferentiableAt ℝ F (e x) :=
    (hF.contDiffAt (hU₀.mem_nhds hz)).differentiableAt (by simp)
  have hed : MDifferentiableAt (𝓡 n) (𝓡 n) e x := hemd.mdifferentiableAt hx.1
  have hcd : MDifferentiableAt (𝓡 d) (𝓡 d) c'.symm (F (e x)) :=
    (mdifferentiable_of_mem_atlas (I := 𝓡 d) hc').mdifferentiableAt_symm (hFt hz)
  have hFe : MDifferentiableAt (𝓡 n) 𝓘(ℝ, 𝔼[d]) (fun z => F (e z)) x :=
    hFd.mdifferentiableAt.comp x hed
  have hchain : ∀ w : TangentSpace (𝓡 n) x,
      mfderiv (𝓡 n) (𝓡 d) (fun z => c'.symm (F (e z))) x w =
        mfderiv (𝓡 d) (𝓡 d) c'.symm (F (e x)) (fderiv ℝ F (e x) (mfderiv (𝓡 n) (𝓡 n) e x w)) := by
    intro w
    have h1 : mfderiv (𝓡 n) (𝓡 d) (fun z => c'.symm (F (e z))) x =
        (mfderiv (𝓡 d) (𝓡 d) c'.symm (F (e x))).comp
          (mfderiv (𝓡 n) 𝓘(ℝ, 𝔼[d]) (fun z => F (e z)) x) :=
      mfderiv_comp (g := c'.symm) (f := fun z => F (e z)) x hcd hFe
    have h2 : mfderiv (𝓡 n) 𝓘(ℝ, 𝔼[d]) (fun z => F (e z)) x =
        (mfderiv 𝓘(ℝ, 𝔼[n]) 𝓘(ℝ, 𝔼[d]) F (e x)).comp (mfderiv (𝓡 n) (𝓡 n) e x) :=
      mfderiv_comp (g := F) (f := e) x hFd.mdifferentiableAt hed
    rw [h1, h2, mfderiv_eq_fderiv]
    rfl
  have hinv : ∀ w : TangentSpace (𝓡 n) x,
      mfderiv (𝓡 n) (𝓡 n) e.symm (e x) (mfderiv (𝓡 n) (𝓡 n) e x w) = w := fun w =>
    congrArg (fun L => L w) (hemd.symm_comp_deriv hx.1)
  have h := hiso (e x) hz (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x v')
  rw [hinv, hinv] at h
  rw [hchain, hchain, ← h, e.left_inv hx.1]

end Isometry

end RicciFlow.Analysis.Manifold
