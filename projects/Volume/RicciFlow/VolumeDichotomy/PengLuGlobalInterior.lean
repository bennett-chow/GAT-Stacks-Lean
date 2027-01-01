/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PengLuExhaustion
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # Global interior convergence from compactness on relatively compact open sets -/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Smooth nonnegative local limits solving the backward equation on each relatively
compact open submanifold give one such limit on the whole open slab. -/
theorem exists_global_conjugate_heat_limit_of_local_limits
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (l h : ℝ) (p : M)
    (f : ℕ → ℝ × M → ℝ)
    (hlocal : ∀ (U : Opens M), Nonempty U → IsCompact (closure (U : Set M)) →
      ∀ (σ : ℕ → ℕ), StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ w : ℝ × M → ℝ,
        ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ w (Ioo l h ×ˢ (U : Set M)) ∧
        (∀ C : Set (ℝ × M), IsCompact C → C ⊆ Ioo l h ×ˢ (U : Set M) →
          TendstoUniformlyOn (fun i => f (σ (τ i))) w atTop C) ∧
        (∀ s ∈ Ioo l h, ∀ x : U, HasDerivAt (fun t => w (t, x.val))
          (-laplacian (LeviCivita ((G s).restrictOpen U)) ((G s).restrictOpen U)
            (fun y : U => w (s, y.val)) x +
            metricScalarAt ((G s).restrictOpen U) x * w (s,x.val)) s) ∧
        ∀ z ∈ Ioo l h ×ˢ (U : Set M), 0 ≤ w z) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ k : ℝ → M → ℝ,
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry k) (Ioo l h ×ˢ univ) ∧
      (∀ s ∈ Ioo l h, ∀ x, 0 ≤ k s x) ∧
      (∀ s ∈ Ioo l h, ∀ x, HasDerivAt (fun t => k t x)
        (-laplacian (LeviCivita (G s)) (G s) (k s) x + metricScalarAt (G s) x * k s x) s) ∧
      ∀ C : Set (ℝ × M), IsCompact C → C ⊆ Ioo l h ×ˢ univ →
        TendstoUniformlyOn (fun i => f (τ i)) (Function.uncurry k) atTop C := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let D := CompactExhaustion.choice M
  obtain ⟨m, hm⟩ := D.exists_mem p
  let U (n : ℕ) : Opens M := ⟨interior (D (m + n + 1)), isOpen_interior⟩
  have hp (n : ℕ) : p ∈ U n := D.subset_interior (by omega) hm
  have hcover (x : M) : ∃ n, x ∈ U n := by
    obtain ⟨n, hn⟩ := D.exists_mem x
    exact ⟨n, D.subset_interior (by omega) hn⟩
  have hc (n : ℕ) : IsCompact (closure (U n : Set M)) :=
    (D.isCompact _).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (D.isCompact _).isClosed)
  let V (n : ℕ) := Ioo l h ×ˢ (U n : Set M)
  have ho (n : ℕ) : IsOpen (V n) := isOpen_Ioo.prod (U n).isOpen
  have hmV : Monotone V := fun i j hij =>
    Set.prod_mono Subset.rfl (interior_mono (D.subset (by omega)))
  let P (n : ℕ) (w : ℝ × M → ℝ) := ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ w (V n) ∧
    (∀ s ∈ Ioo l h, ∀ x : U n, HasDerivAt (fun t => w (t, x.val))
      (-laplacian (LeviCivita ((G s).restrictOpen (U n))) ((G s).restrictOpen (U n))
        (fun y : U n => w (s, y.val)) x +
          metricScalarAt ((G s).restrictOpen (U n)) x * w (s,x.val)) s) ∧
    ∀ z ∈ V n, 0 ≤ w z
  obtain ⟨τ, hτ, v, hv, hlim⟩ := exists_uniform_limit_on_exhaustion V ho hmV f P (by
    intro n σ hσ
    obtain ⟨r, hr, w, hs, hlim, hPDE, hpos⟩ := hlocal (U n) ⟨⟨p, hp n⟩⟩ (hc n) σ hσ
    exact ⟨r, hr, w, ⟨hs, hPDE, hpos⟩, hlim⟩)
  have hvs : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ v (Ioo l h ×ˢ univ) := by
    intro z hz
    obtain ⟨n, hn⟩ := hcover z.2
    obtain ⟨w, hw, he⟩ := hv n
    have hnb := (ho n).mem_nhds (show z ∈ V n from ⟨hz.1, hn⟩)
    exact ((hw.1.contMDiffAt hnb).congr_of_eventuallyEq
      (he.eventuallyEq_of_mem hnb)).contMDiffWithinAt
  refine ⟨τ, hτ, Function.curry v, hvs, ?_, ?_, ?_⟩
  · intro s hs x
    obtain ⟨n, hn⟩ := hcover x
    obtain ⟨w, hw, he⟩ := hv n
    change 0 ≤ v (s, x)
    rw [he (show (s, x) ∈ V n from ⟨hs, hn⟩)]
    exact hw.2.2 (s, x) ⟨hs, hn⟩
  · intro s hs x
    obtain ⟨n, hn⟩ := hcover x
    obtain ⟨w, hw, he⟩ := hv n
    let xu : U n := ⟨x, hn⟩
    have hd := hw.2.1 s hs xu
    have hsli : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => v (s,y)) :=
      contMDiffOn_univ.mp <| hvs.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
        (fun y _ => ⟨hs, mem_univ y⟩)
    have hfn : (fun y : U n => w (s,y.val)) = fun y : U n => v (s,y.val) :=
      funext fun y => (he (show (s, y.val) ∈ V n from ⟨hs, y.2⟩)).symm
    rw [hfn, laplacian_restrictOpen _ _ _ hsli, metricScalarAt_restrictOpen,
      ← he (show (s, xu.val) ∈ V n from ⟨hs, hn⟩)] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact he (show (t,x) ∈ V n from ⟨ht, hn⟩)
  · intro C hC hCS
    apply hlim C hC
    intro z hz
    obtain ⟨n, hn⟩ := hcover z.2
    exact mem_iUnion.mpr ⟨n, (hCS hz).1, hn⟩

end RicciFlow.VolumeDichotomy
