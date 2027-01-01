import IndexTheory.Analysis.KernelOperatorBCF
import IndexTheory.Analysis.VolterraParametrix
import IndexTheory.Geometry.ProductCollarA4Split

/-!
# The interior piece of the Levi parametrix (`B08.InteriorPackage`)

`LeviHeat.InteriorPiece` collects, for one kernel `Gi` (the interior piece `ψ₂(x) φ₂(y) G̃_t(x, y) ∘ Π_y`
of the parametrix `A4Geom.param`), everything the `HeatSide` assembly adds to the collar piece to
obtain `Volterra.ParametrixHyp` and `LeviHeat.CoreHyp` (v6) for the sum:

* the kernels `GiL = D²_x Gi`, the residual `R = ∂_t Gi + GiL`, `RL = D²_x R`, the transposed piece `GT`
  with its residual `RT`;
* continuity (`hGc … hRTc`), the bounds `hR` (`‖R_t‖ ≤ A t^a`), `hRL0` (`RL_t → 0`, no rate),
  `hrow`/`hcol` (`A t^{−β}`), the pointwise heat identity `hGd`, the core columns `hGS`/`hRS`, the weak
  heat identities `hW`/`hWT` and the weighted weak initial limit `hI` (limit `w(y) P_y(b, h(y))`),
  the transposition identity `hdual`, the annihilation `hN` by `N_x`, and the support conditions
  `hRZ`/`hRTZ` on a transition zone `Zt` (`R` vanishes there, `RT` lives there). With the same
  conditions for the collar piece, the cross term of `CoreHyp.hR'R` vanishes identically
  (`integral_comp_eq_zero_of_zone`).

`B08.interiorKernel` is the interior piece read on `↥K`; `B08.InteriorPackage` is `InteriorPiece` for it,
with weight `φ₂`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace IndexTheory

namespace LeviHeat

open KernelBCF

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **The interior piece of a Levi parametrix** and the facts the assembly needs from it. -/
structure InteriorPiece (μ : Measure X) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : X → V →L[ℝ] V →L[ℝ] ℝ) (S : Set ((X →ᵇ V) × (X →ᵇ V))) (T A a β : ℝ)
    (Gi : ℝ → X → X → (V →L[ℝ] V)) (w : X → ℝ) (N : X → V →L[ℝ] V) (Zt : Set X) where
  /-- `D²_x Gi`. -/
  GiL : ℝ → X → X → (V →L[ℝ] V)
  /-- The residual `∂_t Gi + D²_x Gi`. -/
  R : ℝ → X → X → (V →L[ℝ] V)
  /-- `D²_x R`. -/
  RL : ℝ → X → X → (V →L[ℝ] V)
  /-- The transposed piece. -/
  GT : ℝ → X → X → (V →L[ℝ] V)
  /-- Its residual. -/
  RT : ℝ → X → X → (V →L[ℝ] V)
  hGc : ContinuousOn (fun q : ℝ × X × X => Gi q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  hGiLc : ContinuousOn (fun q : ℝ × X × X => GiL q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  hRc : ContinuousOn (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  hRLc : ContinuousOn (fun q : ℝ × X × X => RL q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  hGTc : ContinuousOn (fun q : ℝ × X × X => GT q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  hRTc : ContinuousOn (fun q : ℝ × X × X => RT q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  hR : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a
  hRL0 : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ∀ x y, ‖RL t x y‖ ≤ ε
  hrow : ∀ t ∈ Ioc 0 T, ∀ x, ∫ z, ‖Gi t x z‖ ∂μ ≤ A * t ^ (-β)
  hcol : ∀ t ∈ Ioc 0 T, ∀ z, ∫ x, ‖Gi t x z‖ ∂μ ≤ A * t ^ (-β)
  hGd : ∀ t ∈ Ioo 0 T, ∀ x y, HasDerivAt (fun τ => Gi τ x y) (R t x y - GiL t x y) t
  hGS : ∀ t ∈ Ioo 0 T, ∀ z v,
    (kcol (Volterra.kernelHat Gi hGc t) z v, kcol (Volterra.kernelHat GiL hGiLc t) z v) ∈ S
  hRS : ∀ t ∈ Ioo 0 T, ∀ z v,
    (kcol (Volterra.kernelHat R hRc t) z v, kcol (Volterra.kernelHat RL hRLc t) z v) ∈ S
  hW : ∀ p ∈ S, ∀ (y : X) (b : V), ∀ t ∈ Ioo 0 T,
    HasDerivAt (fun r => Volterra.colPair μ P Gi p.1 r y b)
      (Volterra.colPair μ P R p.1 t y b - Volterra.colPair μ P Gi p.2 t y b) t
  hI : ∀ p ∈ S, ∀ (y : X) (b : V),
    Tendsto (fun r => Volterra.colPair μ P Gi p.1 r y b) (𝓝[>] 0) (𝓝 (w y * P y b (p.1 y)))
  hWT : ∀ p ∈ S, ∀ (y : X) (b : V), ∀ t ∈ Ioo 0 T,
    HasDerivAt (fun r => Volterra.colPair μ P GT p.1 r y b)
      (Volterra.colPair μ P RT p.1 t y b - Volterra.colPair μ P GT p.2 t y b) t
  hdual : ∀ τ x z a b, P x a (Gi τ x z b) = P z (GT τ z x a) b
  hN : ∀ τ, 0 < τ → ∀ x z, (N x).comp (Gi τ x z) = 0 ∧ (N x).comp (R τ x z) = 0
  /-- The residual vanishes on the transition zone `Zt` (in its first variable). -/
  hRZ : ∀ τ, ∀ z ∈ Zt, ∀ y, R τ z y = 0
  /-- The transposed residual lives on the transition zone (in its first variable). -/
  hRTZ : ∀ τ z, z ∉ Zt → ∀ x, RT τ z x = 0

omit [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [BorelSpace X] in
/-- **The `hR'R` cross term vanishes** when `R'` lives on a zone (in its second variable) on which `R`
vanishes (in its first variable). -/
theorem integral_comp_eq_zero_of_zone (μ : Measure X) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {R' R : ℝ → X → X → (V →L[ℝ] V)} {Zt : Set X}
    (hR' : ∀ τ x z, z ∉ Zt → R' τ x z = 0) (hR : ∀ t, ∀ z ∈ Zt, ∀ y, R t z y = 0)
    (τ t : ℝ) (x y : X) : ∫ z, (R' τ x z).comp (R t z y) ∂μ = 0 := by
  have h0 : ∀ z, (R' τ x z).comp (R t z y) = 0 := by
    intro z
    by_cases hz : z ∈ Zt
    · rw [hR t z hz y, ContinuousLinearMap.comp_zero]
    · rw [hR' τ x z hz, ContinuousLinearMap.zero_comp]
  simp only [h0, integral_zero]

end LeviHeat

namespace B08

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]

/-- **The interior piece read on `↥K`**: `Gi_t(x, y) = ψ₂(x) φ₂(y) G̃_t(x, y) ∘ Π_y`, the second summand
of `A4Geom.param`. -/
def interiorKernel (WM : Whitney.Data Euclidean4 M) (I : A4Geom.InteriorKernels M)
    (Pr : M → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n) (ψ₂ φ₂ : M → ℝ) (K : Set M)
    (t : ℝ) (x y : K) : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  (ψ₂ x * φ₂ y) • (I.block WM t x y).comp (Pr y)

/-- **The interior package**: `LeviHeat.InteriorPiece` for the interior piece on `↥K` with weight
`φ₂`. -/
abbrev InteriorPackage (WM : Whitney.Data Euclidean4 M) (I : A4Geom.InteriorKernels M)
    (Pr : M → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n) (ψ₂ φ₂ : M → ℝ) (K : Set M)
    [CompactSpace K] [MeasurableSpace K] (μ : Measure K)
    (P : K → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n →L[ℝ] ℝ)
    (S : Set ((K →ᵇ Whitney.FormFibre4 WM.n) × (K →ᵇ Whitney.FormFibre4 WM.n))) (T A a β : ℝ)
    (N : K → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n) (Zt : Set K) :=
  LeviHeat.InteriorPiece μ P S T A a β (interiorKernel WM I Pr ψ₂ φ₂ K) (fun y => φ₂ y) N Zt

end B08

end IndexTheory
