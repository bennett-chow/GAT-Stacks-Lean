/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGeneratorVariation
import OriginalReverseFunctionalSources

/-! # Physical generator pairing between good endpoints -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The change of the Laplacian pairing between two good times. The
initial representative can be assigned separately at zero. The bounds
on the frozen derivatives are local to the single Dirichlet domain. -/
def nativeDomainPairingContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (V u w),
    nativeForwardHeatPath S hT F V u → nativeForwardRepresentative S hT (c := c) u w →
    let q := S.family.metric c
    let μ := riemannianVolumeMeasure I M q
    let g := fun t => S.family.metric (c - T + t)
    let m := fun t => riemannianVolumeMeasure I M (g t)
    let ν := volume.restrict (Ioo 0 T)
    let L := fun r => laplacian (LeviCivita (g r)) (g r)
    let pt := projIcc 0 T hT.le
    let U := fun t => u (pt t)
    (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => w r x) (L t (w t) x) t) →
    (∀ᵐ t ∂ν, Integrable (fun x => L t (w t) x ^ 2) (m t)) →
    Integrable (fun t => ∫ x, L t (w t) x ^ 2 ∂m t) ν →
    ∀ (f : ℝ → M → ℝ) (a : ℝ → ℝ → M → ℝ) (J : Set ℝ) (G : ℝ → ℝ),
    (∀ᵐ t ∂ν, t ∈ J ∧ f t = w t) → Integrable G ν →
    (∀ t ∈ J, t ∈ Ico 0 T →
      ContMDiff I 𝓘(ℝ) ∞ (f t) ∧ (U t : M → ℝ) =ᵐ[μ] f t ∧
      (∃ z, scalarH1ToL2 q z = U t) ∧ MemLp (L t (f t)) 2 μ ∧
      AEStronglyMeasurable (a t t) μ ∧
      ∃ A : M → ℝ, MemLp A 2 μ ∧ Real.sqrt (∫ x, A x ^ 2 ∂μ) ≤ G t ∧
        ∀ r ∈ Icc t T, ∀ x, HasDerivWithinAt (fun y => L y (f t) x)
          (a r t x) (Icc t T) r ∧ |a r t x| ≤ A x) →
    ∀ k : Lp ℝ 2 μ,
    let P := fun t (v : M → ℝ) => ∫ x, F.scalarL2 k (pt (T - t)) x * v x ∂m t
    ∀ s ∈ J, ∀ b ∈ J, 0 ≤ s → s < b → b < T →
      IntegrableOn (fun t => P t (a t t)) (Ioo s b) ∧
      P b (L b (f b)) - P s (L s (f s)) = ∫ t in Ioo s b, P t (a t t)

open private metric_volume_le from RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport

/-- Recover the actual two physical endpoints from strong frozen variation
and the weak forward and reverse traces on one domain. -/
theorem native_domain_pairing {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeDomainPairingContract S := by
  classical
  intro hS c T hT hKD F V u w hp hw q μ g m ν L pt U hd hi hZ f a J G hj hg hf k P
  obtain ⟨hac, v, _, _, hv⟩ :=
    native_forward_strong_derivative S c T hT F V u w hp hw hd hi hZ
  obtain ⟨p, hp', htest⟩ := native_reverse_fixed_test S hS c T hT hKD F k
  let H₀ := Lp ℝ 2 μ
  have hvar (t : ℝ) (ht : t ∈ J) (ht' : t ∈ Ico 0 T) :
      ∃ (d : ℝ → H₀) (W : H₀),
        (∀ r ∈ Icc t T, (d r : M → ℝ) =ᵐ[μ] L r (f t)) ∧ (W : M → ℝ) =ᵐ[μ] a t t ∧
        ContinuousOn d (Icc t T) ∧
        Tendsto (fun r => (r - t)⁻¹ • (d r - d t)) (𝓝[>] t) (𝓝 W) ∧
        ∀ r ∈ Icc t T, ‖d r - d t‖ ≤ G t * (r - t) := by
    obtain ⟨hft, _, _, hm, ha, A, hA, hcost, hder⟩ := hf t ht ht'
    have hL (r : ℝ) : AEStronglyMeasurable (L r (f t)) μ := by
      have he : L r (f t) = ΔG (g r) ⟨f t, hft⟩ := funext (laplacian_levi_eq _ hft)
      rw [he]
      exact (Δ_g_contMDiff (g r) ⟨f t, hft⟩).continuous.aestronglyMeasurable
    obtain ⟨d, W, he, he', hc, hl, hb⟩ := native_generator_variation μ t T ht'.2
      (fun r => L r (f t)) (fun r => a r t) A hA hm ha (fun r hr => ⟨hL r, hder r hr⟩)
    exact ⟨d, W, he, he', hc, hl, fun r hr =>
      (hb r hr).trans (mul_le_mul_of_nonneg_right hcost (sub_nonneg.mpr hr.1))⟩
  choose! d W hvar' using hvar
  have hpair (t : ℝ) (ht : t ∈ Icc 0 T) (z : H₀) (b : M → ℝ)
      (he : (z : M → ℝ) =ᵐ[μ] b) : p t z = P t b := by
    rw [(hp'.2.1 t ht z).2]
    have hb := F.metricBound (c - T + t)
      ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
    apply integral_congr_ae
    filter_upwards [(Measure.absolutelyContinuous_of_le_smul (metric_volume_le hb)).ae_eq he]
      with x hx
    rw [hx]
  intro s hjs b hjb hs hsb hb
  have hsub : Icc s b ⊆ Ico 0 T := fun _ h => ⟨hs.trans h.1, h.2.trans_lt hb⟩
  have hμ : volume.restrict (Ioo s b) ≤ ν :=
    Measure.restrict_mono (Ioo_subset_Ioo hs hb.le) le_rfl
  have hcont : AbsolutelyContinuousOnInterval U s b := hac.mono (by
    rw [uIcc_of_le hsb.le, uIcc_of_le hT.le]
    exact Icc_subset_Icc hs hb.le)
  have hconst (t : ℝ) (ht : t ∈ Icc s b) : p t (U t) = p s (U s) :=
    (hp'.2.2 V u hp t (Ico_subset_Icc_self (hsub ht))).trans
      (hp'.2.2 V u hp s ⟨hs, (hsb.trans hb).le⟩).symm
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo s b), t ∈ J ∧
      HasDerivAt U (d t t) t ∧ ∀ r ∈ Icc t T, ‖d t r - d t t‖ ≤ G t * (r - t) := by
    filter_upwards [ae_mono hμ hj, ae_mono hμ hv, ae_restrict_mem measurableSet_Ioo]
      with t ht ht' ht''
    have hm := hsub (Ioo_subset_Icc_self ht'')
    have h := hvar' t ht.1 hm
    have he : d t t = v t := by
      apply Lp.ext
      refine (h.1 t ⟨le_rfl, hm.2.le⟩).trans ?_
      rw [ht.2]
      exact ht'.2.1.symm
    exact ⟨ht.1, he.symm ▸ ht'.1, h.2.2.2.2⟩
  have hcost : IntegrableOn G (Ioo s b) := hg.mono_measure hμ
  obtain ⟨hint, he⟩ := native_weak_generator_pairing H₀ s b T J hsb hb hjs hjb
    p U (fun r t => d t r) W G hp'.1.continuousOn hcont hconst hcost hgood (by
      intro t ht ht'
      have hm := hsub ht'
      obtain ⟨hft, hut, ⟨z, hz⟩, _⟩ := hf t ht hm
      obtain ⟨he, _, hc, hl, _⟩ := hvar' t ht hm
      refine ⟨hc, hl, ?_⟩
      intro y hy
      have hz' : (scalarH1ToL2 q z : M → ℝ) =ᵐ[μ] f t := by rwa [hz]
      have htest' := (htest z (f t) hft hz' t y hm.1 hy.1 hy.2 (d t) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact he r ⟨hr.1.le, hr.2.le.trans hy.2⟩)).2
      rwa [hz] at htest')
  have hdiag (t : ℝ) (ht : t ∈ J) (ht' : t ∈ Ico 0 T) :
      p t (d t t) = P t (L t (f t)) :=
    hpair t (Ico_subset_Icc_self ht') _ _ ((hvar' t ht ht').1 t ⟨le_rfl, ht'.2.le⟩)
  have hm : (fun t => p t (W t)) =ᵐ[volume.restrict (Ioo s b)] fun t => P t (a t t) := by
    filter_upwards [hgood, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    have h := hsub (Ioo_subset_Icc_self ht')
    exact hpair t (Ico_subset_Icc_self h) _ _ (hvar' t ht.1 h).2.1
  refine ⟨hint.congr_fun_ae hm, ?_⟩
  rw [← hdiag b hjb ⟨hs.trans hsb.le, hb⟩, ← hdiag s hjs ⟨hs, hsb.trans hb⟩]
  exact he.trans (integral_congr_ae hm)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_domain_pairing))

end DifferentialGeometry.PDE.RicciFlow
end
