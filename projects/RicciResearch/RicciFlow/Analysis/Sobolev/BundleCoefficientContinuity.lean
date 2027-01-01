/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetIntegral

/-!
# Operator-norm continuity of smooth bundle coefficients

A jointly smooth family of bundle homomorphisms induces a continuous family
of operators on each integer Sobolev scale. The time set is arbitrary, so
closed intervals and their one-sided endpoints are retained. Compactness of
the manifold converts joint continuity of finitely many spatial derivatives
into uniform smallness.
-/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology BigOperators

namespace RicciFlow.Analysis.Sobolev

private theorem uniform_small_within
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (f : X → Y → ℝ) {S : Set X} {t : X} (ht : t ∈ S)
    (hf : ContinuousOn (fun p : X × Y => f p.1 p.2) (S ×ˢ univ))
    (hzero : ∀ y, f t y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝[S] t, ∀ y, f q y < ε := by
  have hnear : ∀ y ∈ (univ : Set Y),
      ∀ᶠ p : X × Y in (𝓝[S] t) ×ˢ 𝓝 y, f p.1 p.2 < ε := by
    intro y _
    have h := (hf (t, y) ⟨ht, mem_univ y⟩).eventually_lt_const
      (by simpa only [hzero] using hε)
    simpa only [nhdsWithin_prod_eq, nhdsWithin_univ] using h
  have h : ∀ᶠ p : X × Y in (𝓝[S] t) ×ˢ (𝓝ˢ (univ : Set Y)),
      f p.1 p.2 < ε := isCompact_univ.mem_prod_nhdsSet_of_forall hnear
  exact h.curry.mono fun q hq y => hq.self_of_nhdsSet y (mem_univ y)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private theorem appHs_tendsto_zero
    (g : SmoothRiemannianMetric I M) (b c n : ℕ)
    (Φ : ℝ → SmoothCcTensor g b c) {S : Set ℝ} {t : ℝ} (ht : t ∈ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel b c ℝ E)
        (E := fun x : M => TensorRSSpace b c I x) p.1 ((Φ p.2).toSection p.1))
      (univ ×ˢ S)) (hzero : Φ t = 0) :
    Tendsto (fun q => appHs g b c n (Φ q)) (𝓝[S] t) (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := appHs_uniform g b c n
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : ContinuousAt (fun δ : ℝ => C * Real.sqrt ((n + 1 : ℕ) * δ)) 0 := by
    fun_prop
  have hnear : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ C * Real.sqrt ((n + 1 : ℕ) * δ) < ε :=
    (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and (nhdsWithin_le_nhds
      (hc.eventually_lt_const (by simpa using hε)))
  obtain ⟨δ, hδ, hδbound⟩ := hnear.exists
  have hsmall (i : ℕ) : ∀ᶠ q in 𝓝[S] t, ∀ x : M,
      riemannianFiberNormSq g b (c + i) x
        ((iteratedCovGrad g b c i (Φ q)).toSection x) < δ := by
    apply uniform_small_within _ ht
      (joint_jet_riemannianFiberNormSq g b c i Φ (Subset.refl S) hjoint) _ hδ
    intro x
    have hi : iteratedCovGrad g b c i (0 : SmoothCcTensor g b c) = 0 := by
      induction i with
      | zero => rfl
      | succ j ih => rw [iteratedCovGrad_succ, ih, covGrad_zero]
    rw [hzero, hi, SmoothCcTensor.toSection_zero]
    exact riemannianFiberNormSq_zero g b (c + i) x
  have hall := (Finset.eventually_all (I := Finset.range (n + 1))).mpr
    (fun i _ => hsmall i)
  filter_upwards [hall] with q hq
  have hb := hbound (Φ q) (fun _ => δ) (fun _ _ => hδ.le)
    (fun i hi x => (hq i (Finset.mem_range.mpr (by omega)) x).le)
  have hsum : (∑ i ∈ Finset.range (n + 1), δ) = (n + 1 : ℕ) * δ := by simp
  rw [hsum] at hb
  simpa only [Real.dist_eq, sub_zero, abs_norm] using hb.trans_lt hδbound

/-- Joint smoothness of a bundle coefficient family implies continuity in
operator norm on every integer Sobolev scale, including relative time endpoints. -/
theorem appHs_continuousOn_of_joint
    (g : SmoothRiemannianMetric I M) (b c n : ℕ)
    (Φ : ℝ → SmoothCcTensor g b c) {S : Set ℝ}
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel b c ℝ E)
        (E := fun x : M => TensorRSSpace b c I x) p.1 ((Φ p.2).toSection p.1))
      (univ ×ˢ S)) :
    ContinuousOn (fun q => appHs g b c n (Φ q)) S := by
  intro t ht
  have hconst : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel b c ℝ E)
        (E := fun x : M => TensorRSSpace b c I x) p.1 ((Φ t).toSection p.1))
      (univ ×ˢ S) :=
    (Φ t).toSection.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hsub := joint_rs_sub (fun p : M × ℝ => (Φ p.2).toSection p.1)
    (fun p : M × ℝ => (Φ t).toSection p.1) hjoint hconst
  have hsub' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel b c ℝ E)
        (E := fun x : M => TensorRSSpace b c I x) p.1
          ((Φ p.2 - Φ t).toSection p.1)) (univ ×ˢ S) := by
    simpa only [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply] using hsub
  have hz := appHs_tendsto_zero g b c n (fun q => Φ q - Φ t) ht hsub' (sub_self _)
  have heq (q : ℝ) : appHs g b c n (Φ q - Φ t) =
      appHs g b c n (Φ q) - appHs g b c n (Φ t) := by
    apply ContinuousLinearMap.ext
    intro u
    exact appHs_sub g b c n (Φ q) (Φ t) u
  simp_rw [heq] at hz
  exact tendsto_sub_nhds_zero_iff.mp hz

end RicciFlow.Analysis.Sobolev
