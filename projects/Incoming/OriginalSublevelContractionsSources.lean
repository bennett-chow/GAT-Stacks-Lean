/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelContractions
import OriginalKahlerGeneratorSources

/-! # The physical pairing on the same exhaustion as the action bound -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The same large levels carry the action and the exact change of
Laplacian pairing. All displayed output pairings use ambient volume. -/
def nativeSublevelLaplacianPairingContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (v : M → ℝ) (B : ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v → HasCompactSupport v →
    0 ≤ B → (∀ x, |v x| ≤ B) →
    let g := fun t => S.family.metric (c - T + t)
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let ν := volume.restrict (Ioo 0 T)
    let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 + tensorSq (g t) (ricciBilinear (g t)) x
    let J := fun t => ∫ x, C t x ∂m t
    (∀ t ∈ Icc 0 T, IsKahler (g t)) → (∀ᵐ t ∂ν, Integrable (C t) (m t)) → Integrable J ν →
    let A₀ := (∫ x, normGradSqFun (g 0) v x ∂m 0) + B ^ 2 * ∫ t, J t ∂ν
    ∀ ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∀ᶠ l : ℝ in atTop,
      IsCompact (domain ρ l) → RegularLevel (E := E) ρ l →
      (∀ᵐ t ∂ν, LeviNonnegative (g t) ρ l) →
      let W := nativeStrictSublevel ρ l
      let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
      let SW := solutionOnRestrictOpen S W
      let q := SW.family.metric c
      let μ := riemannianVolumeMeasure 𝓘(ℝ, E) W q
      let h := fun t => SW.family.metric (c - T + t)
      let ξ := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) W (h t)
      let η := fun t => (m t).restrict (domain ρ l)
      let L := Lp ℝ 2 μ
      let f := fun x : W => v (x : M)
      tsupport v ⊆ (W : Set M) ∧ HasCompactSupport f ∧
      (∀ t, Measure.map (Subtype.val : W → M) (ξ t) = η t) ∧
      (∀ t, ∀ x : W, laplacian (LeviCivita (h t)) (h t) f x =
        laplacian (LeviCivita (g t)) (g t) v (x : M)) ∧
      ∃ (F : NativeSlabEvolution (c := c) SW hT) (P : L →L[ℝ] L), ∃ V u w,
        nativeForwardEndpointPairing SW hT F P ∧
        nativeForwardHeatPath SW hT F V u ∧ nativeForwardBalance SW hT F V u ∧
        nativeForwardRepresentative SW hT (c := c) u w ∧
        nativeForwardPhysicalBalance SW hT F V u w ∧
        (∀ t ∈ Ioo 0 T, ∀ x : W,
          HasDerivAt (fun r => w r x) (laplacian (LeviCivita (h t)) (h t) (w t) x) t) ∧
        (∀ t ∈ Ioo 0 T, ∀ x, |w t x| ≤ B) ∧
        (u ⟨0, le_rfl, hT.le⟩ : W → ℝ) =ᵐ[μ] f ∧
        u ⟨T, hT.le, le_rfl⟩ = P (u ⟨0, le_rfl, hT.le⟩) ∧
        (∀ t ∈ Ioo 0 T, nativeSublevelJetAgreement (g t) ρ l (w t)) ∧
        (∀ᵐ t ∂ν, nativeDirichletApproximation (g t) ρ l (nativeSublevelLift W (w t))) ∧
        let Z := fun t => ∫ x, laplacian (LeviCivita (h t)) (h t) (w t) x ^ 2 ∂ξ t
        Integrable Z ν ∧ (∫ t, Z t ∂ν) ≤ A₀ ∧
        nativeActionBound ν η (fun t =>
          tensorSq (g t) (hermitianHessian (g t) (nativeSublevelLift W (w t)))) (A₀ / 2) ∧
        let pt := projIcc 0 T hT.le
        let U := fun t => nativeSublevelLift W (w t)
        let R := fun t x => 2 * tensorPair (g t) (ricciBilinear (g t)) (hessFun (g t) (U t)) x
        ∃ J₀ : Set ℝ, 0 ∈ J₀ ∧ (∀ᵐ t ∂ν, t ∈ J₀) ∧
          ∀ k : L,
          let K := fun t => nativeSublevelLift W (F.scalarL2 k (pt (T - t)))
          let Q := fun t => ∫ x, K t x * R t x ∂m t
          let Y := fun t => ∫ x, K t x *
            laplacian (LeviCivita (g t)) (g t) (if t = 0 then v else U t) x ∂m t
          ∀ s ∈ J₀, ∀ b ∈ J₀, 0 ≤ s → s < b → b < T →
            IntegrableOn Q (Ioo s b) ∧ Y b - Y s = ∫ t in Ioo s b, Q t

local notation "II" => 𝓘(ℝ, E)

/-- Use the action and the pairing on the very same levels. Only the
reverse density is needed to set the ambient integrands to zero off the domain. -/
theorem native_sublevel_laplacian_pairing {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeSublevelLaplacianPairingContract S := by
  classical
  intro hS c T hT hKD v B hv hc hB hvB g m ν C J hk hi hJ A₀ ρ
  have hk' : ∀ᵐ t ∂ν, IsKahler (g t) ∧ Integrable (C t) (m t) := by
    filter_upwards [hi, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    exact ⟨hk t (Ioo_subset_Icc_self ht'), ht⟩
  filter_upwards [native_compact_sublevel_action S hS c T hT hKD v B hv hc hB hvB hk' hJ ρ]
    with l hl
  intro hcl hr hlev W _σW SW q μ h ξ η L f
  obtain ⟨hs, hfc, hmap, hLap, F, P, V, u, w, hP, hp, hb, hw, he, hd, hbound, h0, hT', hj,
    hap, hZ, hA, hact⟩ := hl hcl hr hlev
  refine ⟨hs, hfc, hmap, hLap, F, P, V, u, w, hP, hp, hb, hw, he, hd, hbound, h0, hT', hj,
    hap, hZ, hA, hact, ?_⟩
  intro pt U R
  have hme : MeasurableEmbedding (Subtype.val : W → M) := W.isOpenEmbedding'.measurableEmbedding
  have hkW (t : ℝ) (ht : t ∈ Icc 0 T) : IsKahler (h t) :=
    (native_sublevel_contractions (g t) (hk t ht) W).1
  have hxi (t : ℝ) : Measure.map (Subtype.val : W → M) (ξ t) = η t := hmap t
  have hess : nativeActionBound ν ξ
      (fun t => tensorSq (h t) (hermitianHessian (h t) (w t))) (A₀ / 2) := by
    obtain ⟨Y, hY, hYa, hy⟩ := hact
    refine ⟨Y, hY, hYa, ?_⟩
    filter_upwards [hy, ae_restrict_mem measurableSet_Ioo] with t hyt ht
    let A := tensorSq (g t) (hermitianHessian (g t) (U t))
    let D := tensorSq (h t) (hermitianHessian (h t) (w t))
    have heq : A ∘ (Subtype.val : W → M) = D := funext fun x =>
      ((native_sublevel_contractions (g t) (hk t (Ioo_subset_Icc_self ht)) W).2
        (w t) (hw.2 t ht).1 x).1
    have hi' : Integrable A (η t) := hyt.1
    have hl' : (∫ x, A x ∂η t) ≤ Y t := hyt.2.2
    rw [← hxi t, hme.integrable_map_iff, heq] at hi'
    rw [← hxi t, hme.integral_map] at hl'
    change (∫ x, (A ∘ (Subtype.val : W → M)) x ∂ξ t) ≤ Y t at hl'
    rw [heq] at hl'
    exact ⟨hi', ae_of_all _ (fun x => tensorSq_nonneg _ _ x), hl'⟩
  have hlap : ∀ᵐ t ∂ν,
      Integrable (fun x => laplacian (LeviCivita (h t)) (h t) (w t) x ^ 2) (ξ t) := by
    filter_upwards [hap, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    exact ((hj t ht').2.2 (fun _ _ _ _ _ d => d ^ 2)).2.1.mp ht.2.1
  have hinit : (u (pt 0) : W → ℝ) =ᵐ[μ] f := by
    rw [show pt 0 = ⟨0, le_rfl, hT.le⟩ from projIcc_of_mem _ ⟨le_rfl, hT.le⟩]
    exact h0
  obtain ⟨J₀, hj0, hjt, hpairs⟩ := native_kahler_domain_pairing SW
    (isSolutionOn_restrictOpen S hS W) c T hT hKD F V u w hp hw hkW hd hlap hZ
    (A₀ / 2) hess f (hv.comp contMDiff_subtype_val) hfc hinit
  refine ⟨J₀, hj0, hjt, ?_⟩
  intro k K Q Y s hjs b hjb hs' hsb hb'
  let Z := fun t => F.scalarL2 k (pt (T - t))
  let P' := fun t (z : W → ℝ) => ∫ x, Z t x * z x ∂ξ t
  have mass (t : ℝ) (a : M → ℝ) (d : W → ℝ) (had : ∀ x : W, a x = d x) :
      (∫ x, K t x * a x ∂m t) = P' t d := by
    have hz (x : M) (hx : x ∉ domain ρ l) : K t x * a x = 0 := by
      have h : x ∉ W := fun hh => hx (show ρ x ≤ l from (show ρ x < l from hh).le)
      rw [show K t x = 0 from dite_eq_right h, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    change (∫ x, K t x * a x ∂η t) = _
    rw [← hxi t, hme.integral_map]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change K t x * a x = Z t x * d x
    rw [had, show K t x = Z t x by simp only [K, Z, nativeSublevelLift, dite_eq_left x.property]]
  let Y' := fun t => P' t (laplacian (LeviCivita (h t)) (h t) (if t = 0 then f else w t))
  have hy (t : ℝ) (ht : t ∈ Ico 0 T) : Y t = Y' t := by
    apply mass
    intro x
    by_cases ht0 : t = 0
    · simp only [ht0, ite_true]
      exact (hLap 0 x).symm
    simp only [ite_eq_right ht0]
    exact ((hj t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩).2.2
      (fun _ _ _ _ _ d => d)).1 x
  let Q' := fun t => P' t
    (fun x => 2 * tensorPair (h t) (ricciBilinear (h t)) (hessFun (h t) (w t)) x)
  have hq : Q' =ᵐ[volume.restrict (Ioo s b)] Q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : t ∈ Ioo 0 T := ⟨hs'.trans_lt ht.1, ht.2.trans hb'⟩
    symm
    apply mass
    intro x
    exact congrArg (2 * ·) (((native_sublevel_contractions (g t)
      (hk t (Ioo_subset_Icc_self ht')) W).2 (w t) (hw.2 t ht').1 x).2)
  have hh := hpairs k s hjs b hjb hs' hsb hb'
  refine ⟨hh.1.congr_fun_ae hq, ?_⟩
  rw [hy b ⟨hs'.trans hsb.le, hb'⟩, hy s ⟨hs', hsb.trans hb'⟩]
  exact hh.2.trans (integral_congr_ae hq)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_sublevel_laplacian_pairing))

end DifferentialGeometry.PDE.RicciFlow
end
