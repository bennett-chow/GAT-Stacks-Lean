/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalPairingClock
import OriginalEntropyTensorSources

/-! # Physical entropy square from the compact data -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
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

local notation "II" => 𝓘(ℝ, E)

/-- The representative uses the actual initial Laplacian and the
signed physical derivative. Its formula is independent of b and θ. -/
def nativeCoreSquare {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (ν : ℝ → Measure M)
    (u : ℝ → C^∞⟮II, M; ℝ⟯) (s b : ℝ) : Prop :=
  let g := S.family.metric
  let R := fun t => ∫ x, S.scalar t x ∂ν t
  let m : ℝ := Module.finrank ℝ E
  let E₀ := fun t => ∫ x, normGradSqFun (g t) (u t) x ∂ν t
  let y := fun t => ∫ x, ΔG (g t) (u t) x ∂ν t
  let q := fun t => ∫ x, 2 * tensorPair (g t) (ricciBilinear (g t))
    (hessFun (g t) (u t)) x ∂ν t
  let C := fun t => y s + ∫ x in s..t, q x
  nativeSourceHessianBound S ν u s b ∧ IntegrableOn q (Ioc s b) ∧
    C s = y s ∧ AbsolutelyContinuousOnInterval C s b ∧
    (∀ᵐ t ∂volume.restrict (Ioc s b), HasDerivAt C (q t) t) ∧
    (∀ᵐ t ∂volume.restrict (Ioc s b), y t = C t) ∧
    ∀ θ : ℝ, b ≤ θ →
      let h := fun t => θ - t
      let J := fun t => E₀ t + 2 * h t * C t - h t ^ 2 * R t + m / 2 * h t
      let Z := fun t => nativeEntropyCost (g t) (u t) (h t)
      let W := fun t => ∫ x, Z t x ∂ν t
      (∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (Z t) (ν t)) ∧
        IntegrableOn W (Ioc s b) ∧ 0 ≤ (∫ t in Ioc s b, W t) ∧
        J b + 2 * (∫ t in Ioc s b, W t) ≤ J s

/-- Choose the common family of compact-source heat paths before
the endpoint, the compact core, its datum, the row or the lag. -/
def nativeCompactEntropySquareContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a s T B : ℝ), a < s → 0 ≤ B →
    nativeVarianceGeometry S a T →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ S.scalar t x) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ {X : Type*} [MetricSpace X] (G : Set X) (j : G → M) (l : X → Lp ℝ 2 (μ s)),
    nativeRegularClock S G j s T l →
    ∀ P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ,
    (∀ r ∈ Ico a T, ∀ t ∈ Ioo r T, nativeForcingSlab S r t T ∧ nativeForcingHeat S r t T P) →
    ∃ u : (M →ᵇ ℝ) → ℝ → C^∞⟮II, M; ℝ⟯,
      ∀ b ∈ Ioo s T, nativeSublevelGeometry S s b → IsKahler (g s) → IsKahler (g b) →
      ∃ U : TopologicalSpace.Opens M, nativeOpenLogSlab S U b (b - s) ∧
        (∀ r, ∀ᵐ x ∂μ r, x ∈ (U : Set M)) ∧
        ∀ f : M →ᵇ ℝ, HasCompactSupport f → ContMDiff II 𝓘(ℝ) ∞ f →
        tsupport (⇑f) ⊆ (U : Set M) →
        nativeInteriorHeat S s T (u f) ∧ (∀ x, u f s x = f x) ∧
        ContinuousOn (fun p : ℝ × M => u f p.1 p.2) (Ico s T ×ˢ (univ : Set M)) ∧
        (∀ t ∈ Ioo s T, ∀ x, u f t x = P s t f x ∧ |u f t x| ≤ ‖f‖) ∧
        ∀ (k : ∀ r, Lp ℝ 2 (μ r)) (ρ : ℝ → C^∞⟮II, M; ℝ⟯) (K : ℝ), 0 ≤ K →
        (∀ r ∈ Icc s b, Integrable (k r : M → ℝ) (μ r) ∧ (∫ x, k r x ∂μ r) = 1 ∧
          (∀ᵐ x ∂μ r, 0 ≤ k r x ∧ k r x ≤ K) ∧ ρ r =ᵐ[μ r] k r) →
        let ν := fun r => nativeRowMeasure (μ r) (k r)
        nativeFixedPoleHeat a T ν P → nativeCoreSquare S ν (u f) s b

private lemma row_version {X : Type*} [MeasurableSpace X] (μ : Measure X) (k : Lp ℝ 2 μ)
    (ρ : X → ℝ) (hn : ∀ᵐ x ∂μ, 0 ≤ k x) (he : ρ =ᵐ[μ] k) (f : X → ℝ) :
    (∫ x, ρ x * f x ∂μ) = ∫ x, f x ∂nativeRowMeasure μ k := by
  unfold nativeRowMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn, he] with x hx hx'
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, hx']

/-- The coherent trials come from scalar heat on the same manifold.
Neither the Laplacian representative nor its derivative is supplied.
The compact core and the source path are fixed before the row. -/
theorem native_compact_entropy_square {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCompactEntropySquareContract S := by
  intro hS a s T B ha hB hv hl g μ X _ G j l hclock P hp
  have hs : s ∈ Ico a T := ⟨ha.le, hclock.1⟩
  obtain ⟨u, hu⟩ := native_compact_hessian_action S hS a s T ha.le G j l hclock P (hp s hs)
  refine ⟨u, ?_⟩
  intro b hb hsub hks hkb
  have hg := (hp s hs b hb).1
  have hsc (t) (ht : t ∈ Ioo s T) (x) : -B ≤ metricScalarAt (g t) x :=
    hl t ⟨ha.le.trans ht.1.le, ht.2⟩ x
  obtain ⟨U, hU, hfull, hcore⟩ := native_core_laplacian_pairing S hS s b T B hb.1 hb.2
    hg.1 hB hsc (hg.2 s ⟨le_rfl, hb.1⟩).1 hclock.2.2.2.2.1 hsub hks hkb
  refine ⟨U, hU, hfull, ?_⟩
  intro f hf hd hsup
  obtain ⟨hi, h0, hc, he, hH⟩ := hu f hf hd
  refine ⟨hi, h0, hc, he, ?_⟩
  intro k ρ K hK hk ν hν
  have hn (r) (hr : r ∈ Icc s b) : ∀ᵐ x ∂μ r, 0 ≤ k r x :=
    (hk r hr).2.2.1.mono fun _ hx => hx.1
  have hν' : nativeFixedPoleHeat s T ν P :=
    ⟨fun t ht => hν.1 t ⟨ha.le.trans ht.1, ht.2⟩,
      fun t ht => hν.2 t ⟨ha.le.trans ht.1, ht.2⟩⟩
  have ht := native_coherent_trials S hS a s b T P ha hb.1 hb.2 hv k hn hν'
    (fun t ht => hp t ⟨ha.le.trans ht.1, ht.2.trans hb.2⟩)
  have hi' : Ioo s b ⊆ Ioo s T := Ioo_subset_Ioo_right hb.2.le
  have hc' : Icc s b ⊆ Ico s T := fun _ h => ⟨h.1, h.2.trans_lt hb.2⟩
  have hsf : ⇑(u f s) = ⇑f := funext h0
  obtain ⟨_, hqi, _, _, _, hyl⟩ := hcore k ρ K hK hk ht (u f) ‖f‖ (norm_nonneg _)
    (by rw [hsf]; exact hf) (by rw [hsf]; exact hsup) (hc.mono (prod_mono_left hc'))
    (hi.1.mono (prod_mono_left hi')) (fun t h x => (he t (hi' h) x).2)
    (fun t h => hi.2 t (hi' h))
  unfold nativeCoreSquare
  intro g' R m E₀ y q C
  let L := fun t => ΔG (g t) (u f t)
  let W := fun t x => 2 * tensorPair (g t) (ricciBilinear (g t)) (hessFun (g t) (u f t)) x
  let Y := fun t => ∫ x, ρ t x * L t x ∂μ t
  let Q := fun t => ∫ x, ρ t x * W t x ∂μ t
  have hm (t) (h : t ∈ Icc s b) := row_version (μ t) (k t) (ρ t) (hn t h) (hk t h).2.2.2
  obtain ⟨hq, hcs, hac, hder, hy⟩ := native_physical_pairing_clock s b Y Q y q hb.1
    (fun t h => ⟨hm t h (L t), hm t h (W t)⟩) hqi hyl
  have hess := hH ν hν b hb
  have hk' (t) (h : t ∈ Ioc s b) : IsKahler (g t) := by
    rcases h.2.eq_or_lt with rfl | hlt
    · exact hkb
    exact hsub.1 t ⟨h.1, hlt⟩
  exact ⟨hess, hq, hcs, hac, hder, hy,
    native_forward_entropy_square S hS a T B ν P hν hB hl hp s b ha.le hb.1 hb.2
      hk' _ hess C hac hq hder hy⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_compact_entropy_square))

end DifferentialGeometry.PDE.RicciFlow
end
