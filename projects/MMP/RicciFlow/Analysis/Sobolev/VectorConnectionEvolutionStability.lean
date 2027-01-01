/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorConnectionBoundedEvolution
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Two-rate stability of the actual bounded vector evolutions

The same resolvent family gives a quantitative two-rate estimate and uniform
finite-time Cauchy control on every true-L² vector, using the actual dense operator domain.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The actual bounded generators at two positive rates commute. -/
theorem vectorConnectionYosida_commute (g : SmoothRiemannianMetric I M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (vectorConnectionYosida g r hr).comp (vectorConnectionYosida g s hs) =
      (vectorConnectionYosida g s hs).comp (vectorConnectionYosida g r hr) := by
  have hR : Commute (vectorConnectionResolvent g r hr) (vectorConnectionResolvent g s hs) :=
    vectorConnectionResolvent_commute g r s hr hs
  have hS := (hR.smul_left r).smul_right s
  have hD := (Commute.one_left
    (1-s • vectorConnectionResolvent g s hs)).sub_left
    ((Commute.one_right (r • vectorConnectionResolvent g r hr)).sub_right hS)
  exact ((hD.smul_left r).smul_right s).eq

/-- A bounded generator commutes with the actual evolution at any other positive rate. -/
theorem vectorConnectionYosida_evolution_commute (g : SmoothRiemannianMetric I M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (t : ℝ) (f : TensorL2 1 0 g) :
    vectorConnectionYosida g r hr (vectorConnectionBoundedEvolution g s hs t f) =
      vectorConnectionBoundedEvolution g s hs t (vectorConnectionYosida g r hr f) := by
  have h : Commute (vectorConnectionYosida g r hr) (vectorConnectionYosida g s hs) :=
    vectorConnectionYosida_commute g r s hr hs
  exact congrArg (fun F : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g => F f)
    ((h.neg_right.smul_right t).exp_right.eq)

/-- Actual bounded evolutions at two positive rates commute at arbitrary real times. -/
theorem vectorConnectionBoundedEvolution_rates_commute (g : SmoothRiemannianMetric I M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (u v : ℝ) :
    (vectorConnectionBoundedEvolution g r hr u).comp (vectorConnectionBoundedEvolution g s hs v) =
      (vectorConnectionBoundedEvolution g s hs v).comp
        (vectorConnectionBoundedEvolution g r hr u) := by
  have h : Commute (vectorConnectionYosida g r hr) (vectorConnectionYosida g s hs) :=
    vectorConnectionYosida_commute g r s hr hs
  exact (((h.neg_left.neg_right).smul_left u).smul_right v).exp.eq

private lemma mixed_hasDerivAt (g : SmoothRiemannianMetric I M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (t u : ℝ) (f : TensorL2 1 0 g) :
    HasDerivAt (fun v => vectorConnectionBoundedEvolution g r hr (t-v)
      (vectorConnectionBoundedEvolution g s hs v f))
      (vectorConnectionBoundedEvolution g r hr (t-u)
        (vectorConnectionBoundedEvolution g s hs u
          (vectorConnectionYosida g r hr f-vectorConnectionYosida g s hs f))) u := by
  have hl : HasDerivAt (fun v => vectorConnectionBoundedEvolution g r hr (t-v))
      ((vectorConnectionYosida g r hr) * vectorConnectionBoundedEvolution g r hr (t-u)) u := by
    have hd := (hasDerivAt_exp_smul_const' (-vectorConnectionYosida g r hr) (t-u)).scomp u
      ((hasDerivAt_const u t).sub (hasDerivAt_id u))
    simpa only [Function.comp_def, zero_sub, neg_one_smul, neg_mul, neg_neg,
      vectorConnectionBoundedEvolution] using hd
  have hd := hl.clm_apply (vectorConnectionBoundedEvolution_hasDerivAt g s hs f u)
  convert hd using 1
  simp only [mul_apply_eq_comp, map_neg, map_sub]
  rw [vectorConnectionBoundedEvolution_commute,vectorConnectionYosida_evolution_commute,
    vectorConnectionBoundedEvolution_commute]
  abel

/-- The same two-rate evolutions satisfy a quantitative stability bound on every true-L² vector. -/
theorem vectorConnectionBoundedEvolution_two_rate_bound (g : SmoothRiemannianMetric I M)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (t : ℝ) (ht : 0 ≤ t) (f : TensorL2 1 0 g) :
    ‖vectorConnectionBoundedEvolution g r hr t f-vectorConnectionBoundedEvolution g s hs t f‖ ≤
      t * ‖vectorConnectionYosida g r hr f-vectorConnectionYosida g s hs f‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := (0 : ℝ)) (b := t)
    (fun u _ => (mixed_hasDerivAt g r s hr hs t u f).hasDerivWithinAt)
    (fun u hu =>
      (vectorConnectionBoundedEvolution_contract g r hr (t-u) (by linarith [hu.2]) _).trans
        (vectorConnectionBoundedEvolution_contract g s hs u hu.1 _)) t ⟨ht,le_rfl⟩
  simpa only [sub_self,sub_zero,vectorConnectionBoundedEvolution_zero,
    ContinuousLinearMap.id_apply,norm_sub_rev,mul_comm] using h

private lemma uniform_on_domain (g : SmoothRiemannianMetric I M)
    (r s : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hs : ∀ n, 0 < s n)
    (htr : Tendsto r atTop atTop) (hts : Tendsto s atTop atTop)
    (z : (vectorWeakConnectionLaplacian g).domain) (T : ℝ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
      ‖vectorConnectionBoundedEvolution g (r n) (hr n) t z-
        vectorConnectionBoundedEvolution g (s m) (hs m) t z‖ ≤ T * (2*δ) := by
  have er := (tendsto_iff_norm_sub_tendsto_zero.mp
    (vectorConnectionRegularization_graph_tendsto g r hr htr z).snd_nhds).eventually
      (gt_mem_nhds hδ)
  have es := (tendsto_iff_norm_sub_tendsto_zero.mp
    (vectorConnectionRegularization_graph_tendsto g s hs hts z).snd_nhds).eventually
      (gt_mem_nhds hδ)
  obtain ⟨Nr,hNr⟩ := eventually_atTop.mp er
  obtain ⟨Ns,hNs⟩ := eventually_atTop.mp es
  refine ⟨max Nr Ns,fun n hn m hm t ht => ?_⟩
  have h₁ := hNr n ((le_max_left Nr Ns).trans hn)
  have h₂ := hNs m ((le_max_right Nr Ns).trans hm)
  have htri := norm_sub_le_norm_sub_add_norm_sub (vectorConnectionYosida g (r n) (hr n) z)
    (vectorWeakConnectionLaplacian g z) (vectorConnectionYosida g (s m) (hs m) z)
  rw [norm_sub_rev (vectorWeakConnectionLaplacian g z)] at htri
  have hcross : ‖vectorConnectionYosida g (r n) (hr n) z-
      vectorConnectionYosida g (s m) (hs m) z‖ ≤ 2*δ := by linarith
  exact (vectorConnectionBoundedEvolution_two_rate_bound g _ _ _ _ t ht.1 z).trans
    ((mul_le_mul_of_nonneg_left hcross ht.1).trans
      (mul_le_mul_of_nonneg_right ht.2 (by positivity)))

/-- Two arbitrary positive-rate sequences are uniformly Cauchy on finite nonnegative time slabs. -/
theorem vectorConnectionBoundedEvolution_uniform_cauchy (g : SmoothRiemannianMetric I M)
    (r s : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hs : ∀ n, 0 < s n)
    (htr : Tendsto r atTop atTop) (hts : Tendsto s atTop atTop)
    (f : TensorL2 1 0 g) (T : ℝ) (hT : 0 ≤ T) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
      ‖vectorConnectionBoundedEvolution g (r n) (hr n) t f-
        vectorConnectionBoundedEvolution g (s m) (hs m) t f‖ < ε := by
  obtain ⟨z,hz,hzf⟩ := Metric.mem_closure_iff.mp
    (dense_vectorWeakConnectionLaplacian_domain g f) (ε/8) (by positivity)
  rw [dist_eq_norm] at hzf
  let δ := ε/(8*(T+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : (T+1)*δ = ε/8 := by dsimp [δ]; field_simp
  obtain ⟨N,hN⟩ := uniform_on_domain g r s hr hs htr hts ⟨z,hz⟩ T δ hδ
  refine ⟨N,fun n hn m hm t ht => ?_⟩
  have hd := hN n hn m hm t ht
  have h₁ := vectorConnectionBoundedEvolution_contract g (r n) (hr n) t ht.1 (f-z)
  have h₂ := vectorConnectionBoundedEvolution_contract g (s m) (hs m) t ht.1 (z-f)
  rw [map_sub] at h₁ h₂
  rw [norm_sub_rev z f] at h₂
  have htri₁ := norm_sub_le_norm_sub_add_norm_sub
    (vectorConnectionBoundedEvolution g (r n) (hr n) t f)
    (vectorConnectionBoundedEvolution g (r n) (hr n) t z)
    (vectorConnectionBoundedEvolution g (s m) (hs m) t f)
  have htri₂ := norm_sub_le_norm_sub_add_norm_sub
    (vectorConnectionBoundedEvolution g (r n) (hr n) t z)
    (vectorConnectionBoundedEvolution g (s m) (hs m) t z)
    (vectorConnectionBoundedEvolution g (s m) (hs m) t f)
  nlinarith

/-- Every positive-rate sequence tending to infinity is Cauchy at each nonnegative time. -/
theorem vectorConnectionBoundedEvolution_cauchySeq (g : SmoothRiemannianMetric I M)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (htr : Tendsto r atTop atTop)
    (f : TensorL2 1 0 g) (t : ℝ) (ht : 0 ≤ t) :
    CauchySeq (fun n => vectorConnectionBoundedEvolution g (r n) (hr n) t f) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := vectorConnectionBoundedEvolution_uniform_cauchy g r r hr hr htr htr f t ht ε hε
  exact ⟨N,fun n hn m hm => by simpa only [dist_eq_norm] using hN n hn m hm t ⟨ht,le_rfl⟩⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
