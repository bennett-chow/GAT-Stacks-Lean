/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolic

/-!
# Time localization of the heat-flow limit on a `LocalFlowLimit`

The time localization of IC-45 (`LocalFlowLimit.exists_heat_smooth_limit`): smooth subsequential
limits of pulled-back bounded heat flows on a shorter time slab `(t₀, t)`, for any
`t₀ ∈ [(s + t)/2, t)`, where the heat flows are only required to exist, be smooth, solve the heat
equation and be bounded on `(t₀, t)`. This is Bamler's Claim 9.23.4(b) on the left-open slab
`(t₀, t)`, in the form used in the proof of Claim 9.23.4(d) (heat flows started at original times
`t* - τ_k ≥ (s + t)/2`).

The proof is that of `exists_heat_smooth_limit` with the engine time `forwardTime t (t - t₀)`
(`σ ↦ σ - t₀`) and the engine horizon `t - t₀ ≤ (t - s)/2` in place of `forwardTime t ((t - s)/2)`
and `(t - s)/2`. The coefficient hypotheses on `(0, t - t₀)` are reflections, at engine time
`(t - t₀) - τ`, of the backward ones on `(0, (t - s)/2)`; the original flows are still required to
be Ricci flows on the whole convergence window `[(s + t)/2, t]`.

## Main results

- `Parabolic.preimage_forwardTime_sub_Ioo`: engine times `(0, t - t₀)` of `forwardTime t (t - t₀)`
  are original times `(t₀, t)`.
- `LocalFlowLimit.hasDerivAt_pullbackFun_forward_sub`: the pulled-back heat equation in the engine
  time `forwardTime t (t - t₀)`, for heat flows on `(t₀, t)`.
- `LocalFlowLimit.parabolicCoefficientConvergence_forward_of_le`: the coefficient hypotheses of the
  pulled-back heat equation on any engine horizon `T' ≤ (t - s)/2`.
- `LocalFlowLimit.exists_heat_smooth_limit_of_le`: **the time-localized heat-flow limit.** All the
  hypotheses and conclusions of `exists_heat_smooth_limit` (including `C^∞` convergence on compacts
  in every smooth chart), with the slab `((s + t)/2, t)` replaced by `(t₀, t)` in the hypotheses on
  `u` and in every conclusion.
-/

open Set Metric Filter Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Geometry.Flow.Compactness RicciFlow.Geometry.Measure
open scoped Manifold ContDiff Topology BigOperators NNReal ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

namespace Parabolic

/-- Engine times `(0, t - t₀)` of the forward time `forwardTime t (t - t₀)` (`σ ↦ σ - t₀`) are
original times `(t₀, t)`. -/
theorem preimage_forwardTime_sub_Ioo (t₀ t : ℝ) :
    forwardTime t (t - t₀) ⁻¹' Ioo 0 (t - t₀) = Ioo t₀ t := by
  ext σ
  simp only [mem_preimage, forwardTime_apply, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end Parabolic

open Parabolic

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

namespace LocalFlowLimit

/-- **The pulled-back heat equation on a slab, in engine time.** If the `u i` solve the heat
equation `∂_σ u = Δ_{g(σ)} u` on `(t₀, t)`, the pulled-back functions solve `∂_τ w = Δ_{m(τ)} w`
in the engine time `τ = (t - t₀) - (t - σ) = σ - t₀ ∈ (0, t - t₀)`, with
`m(τ) = pullback k (t - ((t - t₀) - τ))`. For `t₀ = (s + t)/2` this is
`hasDerivAt_pullbackFun_forward`. -/
theorem hasDerivAt_pullbackFun_forward_sub [∀ i, SigmaCompactSpace (M i)]
    (L : LocalFlowLimit g y hst r R) (u : ∀ i, ℝ → M i → ℝ) {t₀ : ℝ}
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo t₀ t ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo t₀ t, ∀ x,
      HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x) σ)
    (k : ℕ) :
    ∀ τ ∈ Ioo 0 (t - t₀), ∀ x : L.domain,
      HasDerivAt
        (fun τ' => L.pullbackFun u k ((forwardTime t (t - t₀)).symm τ', x.val))
        (laplacian (LeviCivita (L.pullback k (t - ((t - t₀) - τ))))
          (L.pullback k (t - ((t - t₀) - τ)))
          (fun z : L.domain => L.pullbackFun u k ((forwardTime t (t - t₀)).symm τ, z.val))
          x) τ := by
  intro τ hτ x
  have hσ : t - ((t - t₀) - τ) ∈ Ioo t₀ t :=
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hslice : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u (L.sub k) (t - ((t - t₀) - τ))) univ :=
    (hu k).comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      fun z _ => ⟨hσ, mem_univ z⟩
  have hlap := laplacian_localPull_of_contMDiffOn (g (L.sub k) (t - ((t - t₀) - τ)))
    (L.domainMap k) (L.isLocalDiffeomorph_domainMap k) isOpen_univ hslice x (mem_univ _)
  rw [← L.pullback_eq_localPullMetric] at hlap
  have hd := (hPDE k _ hσ (L.domainMap k x)).comp τ
    (((hasDerivAt_id' τ).const_sub (t - t₀)).const_sub t)
  have key : laplacian (LeviCivita (L.pullback k (t - ((t - t₀) - τ))))
        (L.pullback k (t - ((t - t₀) - τ)))
        (fun z : L.domain => L.pullbackFun u k ((forwardTime t (t - t₀)).symm τ, z.val))
        x =
      laplacian (LeviCivita (g (L.sub k) (t - ((t - t₀) - τ))))
          (g (L.sub k) (t - ((t - t₀) - τ))) (u (L.sub k) (t - ((t - t₀) - τ)))
          (L.domainMap k x) * -(-1) := by
    change laplacian (LeviCivita (L.pullback k (t - ((t - t₀) - τ))))
        (L.pullback k (t - ((t - t₀) - τ)))
        (u (L.sub k) (t - ((t - t₀) - τ)) ∘ L.domainMap k) x = _
    rw [hlap]
    ring
  rw [key]
  exact hd

/-- **The coefficient hypotheses for the pulled-back heat equation on a shorter engine horizon.**
For `T' ≤ (t - s)/2`, in the engine time `τ ∈ (0, T')`, the metric families
`τ ↦ pullback n (t - (T' - τ))` with zero potential converge to `τ ↦ limit (t - (T' - τ))` in the
sense of `ParabolicCoefficientConvergence`: the coefficients are the reflections, at engine time
`T' - τ ∈ (0, (t - s)/2)`, of the backward ones (`parabolicCoefficientConvergence_backward`). For
`T' = (t - s)/2` this is `parabolicCoefficientConvergence_forward`. -/
theorem parabolicCoefficientConvergence_forward_of_le [∀ i, SigmaCompactSpace (M i)]
    (L : LocalFlowLimit g y hst r R)
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    {T' : ℝ} (hT' : T' ≤ (t - s) / 2) :
    ParabolicCoefficientConvergence L.domain T'
      (fun n τ => L.pullback n (t - (T' - τ)))
      (fun τ => L.limit (t - (T' - τ))) (fun _ _ _ => 0) (fun _ _ => 0) where
  contDiffOn := by
    intro p a b ha hab hb
    have hbwd := (L.parabolicCoefficientConvergence_backward hS hslab hreg).contDiffOn p
      (a := T' - b) (b := T' - a) (by linarith) (by linarith) (by linarith)
    have he : ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (T' - z.1, z.2)) :=
      (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    have hm : MapsTo (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (T' - z.1, z.2))
        (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target))
        (Icc (T' - b) (T' - a) ×ˢ
          ((toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target)) :=
      fun z hz => ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
    refine ⟨fun n => ⟨fun i j => (((hbwd.1 n).1 i j).comp he.contDiffOn hm).congr
          fun z _ => ?_, ((hbwd.1 n).2.1.comp he.contDiffOn hm).congr fun z _ => ?_,
        (contDiffOn_const (c := (0 : ℝ))).congr fun _ _ => rfl⟩,
      fun i j => ((hbwd.2.1 i j).comp he.contDiffOn hm).congr fun z _ => ?_,
      (hbwd.2.2.1.comp he.contDiffOn hm).congr fun z _ => ?_,
      (contDiffOn_const (c := (0 : ℝ))).congr fun _ _ => rfl⟩ <;>
    simp only [Function.comp_apply, parabolicChartPrincipalCoefficient,
      parabolicChartDriftCoefficient, parabolicChartChristoffelCoefficient, euclideanChartPoint,
      parabolicPoint_time, parabolicPoint_space]
  tendstoUniformlyOn := by
    intro p a b ha hab hb K hK hKt q m
    have hj := (L.parabolicCoefficientConvergence_backward hS hslab hreg).tendstoUniformlyOn p
      (a := T' - b) (b := T' - a) (by linarith) (by linarith) (by linarith) hK hKt q m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · have h := tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_sub
        (fun n τ w => parabolicChartPrincipalCoefficient (fun τ' => L.pullback n (t - τ')) p i j
          (parabolicPoint τ w))
        (fun τ w => parabolicChartPrincipalCoefficient (fun τ' => L.limit (t - τ')) p i j
          (parabolicPoint τ w)) T' a b K q m (hj.1 i j)
      simp only [parabolicChartPrincipalCoefficient, euclideanChartPoint, parabolicPoint_time,
        parabolicPoint_space] at h ⊢
      exact h
    · have h := tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_sub
        (fun n τ w => ∑ k, parabolicChartDriftCoefficient (fun τ' => L.pullback n (t - τ')) p k
          (parabolicPoint τ w) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
        (fun τ w => ∑ k, parabolicChartDriftCoefficient (fun τ' => L.limit (t - τ')) p k
          (parabolicPoint τ w) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
        T' a b K q m hj.2.1
      simp only [parabolicChartPrincipalCoefficient, parabolicChartDriftCoefficient,
        parabolicChartChristoffelCoefficient, euclideanChartPoint, parabolicPoint_time,
        parabolicPoint_space] at h ⊢
      exact h
    · exact Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
        Eventually.of_forall fun n z _ => by simpa using hε
  elliptic := by
    intro p a b ha hab hb K hK hKt
    exact L.exists_eventual_ellipticity (c := t - (T' - a)) (by linarith) (by linarith)
      (fun τ => t - (T' - τ)) (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) p hK hKt

/-- **Smooth limits of pulled-back bounded heat flows on a shorter slab** (Bamler, Claim 9.23.4(b)
on `(t₀, t)`, as used in the proof of Claim 9.23.4(d)). Let `L` be a local flow limit whose
original flows are Ricci flows on a time interval `D` containing the convergence window
`[(s + t)/2, t]`, let `(s + t)/2 ≤ t₀ < t`, and let `u i` be smooth on `(t₀, t) × M i`, solve the
heat equation `∂_σ u = Δ_{g(σ)} u` there, and satisfy `|u| ≤ C` there (no sign condition). Then
there are a strictly increasing `φ` and `v : ℝ × Q → ℝ`, smooth on `S = (t₀, t) × domain` with
`|v| ≤ C` there, such that the pull-backs `(σ, q) ↦ u_{sub (φ n)}(σ, chart_{φ n} q)` converge to `v`
locally uniformly on `S`, uniformly on compacts of `S`, and in `C^∞` on compacts in every smooth
chart of `ℝ × Q`; and `v` solves the heat equation of the limit flow on `S`. For
`t₀ = (s + t)/2` this is `exists_heat_smooth_limit`. -/
theorem exists_heat_smooth_limit_of_le [∀ i, SigmaCompactSpace (M i)]
    (L : LocalFlowLimit g y hst r R)
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    {t₀ : ℝ} (ht₀ : (s + t) / 2 ≤ t₀) (ht₀t : t₀ < t)
    (u : ∀ i, ℝ → M i → ℝ) {C : ℝ}
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo t₀ t ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo t₀ t, ∀ x,
      HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x) σ)
    (hC : ∀ k, ∀ σ ∈ Ioo t₀ t, ∀ x, |u (L.sub k) σ x| ≤ C) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.Q → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ v (Ioo t₀ t ×ˢ (L.domain : Set L.Q)) ∧
      TendstoLocallyUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop
        (Ioo t₀ t ×ˢ (L.domain : Set L.Q)) ∧
      (∀ K, K ⊆ Ioo t₀ t ×ˢ (L.domain : Set L.Q) → IsCompact K →
        TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K) ∧
      (∀ c : OpenPartialHomeomorph (ℝ × L.Q) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
          ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts
          (c.target ∩ c.symm ⁻¹' (Ioo t₀ t ×ˢ (L.domain : Set L.Q)))
          (fun n z => L.pullbackFun u (φ n) (c.symm z)) (fun z => v (c.symm z))) ∧
      (∀ σ ∈ Ioo t₀ t, ∀ x : L.domain,
        HasDerivAt (fun σ' => v (σ', x.val))
          (laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => v (σ, z.val)) x)
          σ) ∧
      ∀ z ∈ Ioo t₀ t ×ˢ (L.domain : Set L.Q), |v z| ≤ C := by
  have : Nonempty L.domain := ⟨⟨L.center, L.center_mem⟩⟩
  have hS' : (forwardTime t (t - t₀) ⁻¹' Ioo 0 (t - t₀)) ×ˢ (L.domain : Set L.Q) =
      Ioo t₀ t ×ˢ (L.domain : Set L.Q) := by
    rw [preimage_forwardTime_sub_Ioo]
  have hf (n : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (L.pullbackFun u n)
      ((forwardTime t (t - t₀) ⁻¹' Ioo 0 (t - t₀)) ×ˢ (L.domain : Set L.Q)) := by
    rw [hS']
    exact L.contMDiffOn_pullbackFun u hu n
  obtain ⟨φ, v, hφ, hvs, hvl, hvc, hvch, hvpde, -⟩ :=
    exists_smooth_limit_of_parabolic_family L.domain (forwardTime t (t - t₀))
      (contDiff_forwardTime t _) (contDiff_forwardTime_symm t _) (by linarith : 0 < t - t₀)
      (L.parabolicCoefficientConvergence_forward_of_le hS hslab hreg
        (by linarith : t - t₀ ≤ (t - s) / 2)) (L.pullbackFun u) hf
      (fun n τ hτ x => (L.hasDerivAt_pullbackFun_forward_sub u hu hPDE n τ hτ x).congr_deriv
        (by simp only [zero_mul, add_zero]))
      (fun p a₀ a b _ _ x₀ ha₀ ha₀a hab hbT _ _ _ _ =>
        ⟨C.toNNReal, Eventually.of_forall fun n τ hτ w _ => by
          simp only [timeSpacetimeChart_symm_apply, pullbackFun_apply, forwardTime_symm_apply]
          exact (hC n _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ _).trans
            (Real.le_coe_toNNReal C)⟩)
  rw [hS'] at hvs hvl hvc hvch
  refine ⟨φ, v, hφ, hvs, hvl, hvc, hvch, fun σ hσ x => ?_, fun z hz => ?_⟩
  · have hτ : (t - t₀) - (t - σ) ∈ Ioo 0 (t - t₀) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have h := (hvpde _ hτ x).comp σ (((hasDerivAt_id' σ).const_sub t).const_sub (t - t₀))
    simp only [Function.comp_def, forwardTime_symm_apply, sub_sub_cancel, zero_mul,
      add_zero] at h
    convert h using 1
    ring
  · exact le_of_tendsto' ((continuous_abs.tendsto _).comp (hvl.tendsto_at hz))
      fun n => hC (φ n) z.1 hz.1 _

end LocalFlowLimit

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
