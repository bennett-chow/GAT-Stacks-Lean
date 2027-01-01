module

public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Defs
public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.IntervalTransport

/-!
# Black box 7: Conjugate heat kernel existence on closed Ricci flows

Minimal verbatim existence black-box axiom for a smooth conjugate heat kernel on a closed Ricci
flow (promoted from `GenericTypeI/Pending/` under Author Decision 2026-11-25).

## Field-by-field source attribution for `HeatKernelExistsCompactStatement`

`HeatKernelExistsCompactStatement` asserts, on a compact interval `[a, b]` (`a < b`), the
existence of a two-point function `K(x, t; y, s)` satisfying `IsHeatKernel S K` (6 fields) and
`IsHeatKernelSmooth (closed a b) K` (5 fields), defined in
`DGExt/Geometry/Flow/RicciFlow/HeatKernel/Defs.lean:102-230`.  **Exact attribution of each field
(BB7 remains UNSIGNED pending author provision of Guenther 2002 / Chow et al. Part III Ch. 24 in
`sources/` or a Lean derivation of duality and joint smoothness):**

1. **Forward fundamental solution at fixed initial time `s` (`sliceSmooth_left`, `heat_eq`,
   `jointSmooth_left`, `jointCont_left`, and the forward initial delta property):**
   * M. Carfora, with an appendix by S. Romano, *The conjugate linearized Ricci flow on closed
     3-manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 8 (2009), 681–724, Theorem A.1 on
     p. 717 (= arXiv:0710.3342v4, Theorem 7.1,
     `sources/Carfora/src-0710.3342v4/LinearRicciSNS.tex:1392-1406`; published PDF
     `sources/Carfora/carfora-romano-asnsp-2009-published.pdf`, p. 717).
     *Scope boundary:* Carfora–Romano states a fixed-initial-time fundamental solution
     `K_{(t, τ)}(x, y)` (line 1399) solving `(∂_t + H_t) K = 0` in `(x, t)` with delta limit
     `lim_{t → 0} ∫ K_t(x, y) s(y) dμ_{g(t)}(y) = s(x)` (line 1395, integrating in `y`).  It
     does **not** state the conjugate equation in `(y, s)`, the terminal delta limit as `s ↗ t`,
     or joint smoothness in all four variables `((t, x), (s, y))`.
2. **Forward + conjugate equations and both delta limits (`heat_initial`, `sliceSmooth_right`,
   `conj_heat_eq`, `conj_heat_terminal`, `jointSmooth_right`, `jointCont_right`):**
   * R. H. Bamler, *Entropy and heat kernel bounds on a Ricci flow background*,
     arXiv:2008.07093v3, §2.3 (`sources/BamEntropy/src-2008.07093v3/HK08-arxiv-3.tex:349-366`),
     which states `□ K(·, ·; y, s) = 0`, `lim_{t ↘ s} K(·, t; y, s) = δ_y` (lines 350–351), by
     duality `□* K(x, t; ·, ·) = 0`, `lim_{s ↗ t} K(x, t; ·, s) = δ_x` (lines 352–353), and
     smoothness in `(y, s)` via `f ∈ C^∞(M × (I ∩ (-∞, t)))` (line 366).
3. **Joint smoothness in both spacetime pairs (`jointSmooth_all`,
   `DGExt/Geometry/Flow/RicciFlow/HeatKernel/Defs.lean:226-230`):**
   * Neither `sources/Carfora` nor `sources/BamEntropy` explicitly states joint `C^∞` smoothness
     of `((t, x), (s, y)) ↦ K(x, t; y, s)` on `{(s, t) | s < t}`.  The standard published
     sources treating the fundamental solution for evolving metrics are C. M. Guenther, *The
     fundamental solution on manifolds with time-dependent metrics*, J. Geom. Anal. 12 (2002),
     425–436 (cited in `LinearRicciSNS.tex:1379, 1655`), and B. Chow et al., *The Ricci Flow:
     Techniques and Applications. Part III. Geometric-Analytic Aspects*, AMS MSM 163 (2010),
     Chapter 24 ("Heat Kernel for Evolving Metrics", title confirmed in `MSM206/tex/main.tex:194`;
     volume cited in `HK08-arxiv-3.bbl:54-59`).  **Neither text is currently on disk in `sources/`**
     (flagged in `the project notes` row 7 and `the project notes` Q5); theorem numbers inside them are
     therefore not cited unverified, and BB7 remains **UNSIGNED**.

## Proved passages from `heatKernel_exists_compact` to `HeatKernelExistsUniqueStatement`
1. **Compact-to-genuine interval patching (`theorem heatKernel_exists`, proved below):**
   Patches the compact-interval kernels over all subintervals `[s, t] ⊆ D.carrier` using
   `heatKernel_unique` on overlaps.
2. **Uniqueness, unit mass, semigroup, nonnegativity, positivity, and component reduction
   (ALL PROVED UNCONDITIONALLY in `DGExt/Geometry/Flow/RicciFlow/HeatKernel/Basic.lean`):**
   * `heatKernel_unitMass` (`IsHeatKernelUnitMass S K`)
   * `heatKernel_semigroup` (`IsHeatKernelSemigroup S K`)
   * `heatKernel_unique` (uniqueness among smooth heat kernels on `D`)
   * `heatKernel_nonneg`, `heatKernel_positive`, `heatKernel_component`
   Thus `heatKernel_exists_unique : HeatKernelExistsUniqueStatement` is a **proved theorem** from
   `heatKernel_exists_compact` alone; unit mass, semigroup, uniqueness, and genuine-interval
   extension are all Lean-proved rather than axiomatized. -/

@[expose] public section

set_option autoImplicit false

namespace GenericTypeI.Blackbox

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Integral.Measure
open Filter Set
open scoped Manifold ContDiff Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I (⊤ : ℕ∞) M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

/-- Existence statement for a smooth conjugate heat kernel on a closed Ricci flow over a genuine
time interval: `∃ K, IsHeatKernel S K ∧ IsHeatKernelSmooth D K`.  Unit mass, semigroup,
and uniqueness are NOT assumed here; they are proved unconditionally in
`DGExt/Geometry/Flow/RicciFlow/HeatKernel/Basic.lean`. -/
def HeatKernelExistsStatement [CompactSpace M] [BoundarylessManifold I M] : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine → ∀ (S : SolutionOn (I := I) (M := M) D),
    IsSolutionOn (I := I) S →
      ∃ K : M → ℝ → M → ℝ → ℝ,
        IsHeatKernel (I := I) S K ∧ IsHeatKernelSmooth (I := I) D K

/-- Compact-interval existence statement: for every compact time interval `[a, b]` with `a < b`
and every smooth Ricci flow `S` on it, there is a smooth two-point heat kernel for `S` on `[a, b]`
satisfying `IsHeatKernel` (6 fields) and `IsHeatKernelSmooth` (5 fields, including
`jointSmooth_all`).  See the module docstring for the field-by-field attribution across
Carfora–Romano Thm. A.1/7.1, Bamler §2.3, and Guenther 2002 / Chow et al. Part III Ch. 24; the
passage from compact intervals to arbitrary genuine intervals is proved in `heatKernel_exists`. -/
def HeatKernelExistsCompactStatement [CompactSpace M] [BoundarylessManifold I M] : Prop :=
  ∀ (a b : ℝ) (hab : a < b)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le)),
    IsSolutionOn (I := I) S →
      ∃ K : M → ℝ → M → ℝ → ℝ,
        IsHeatKernel (I := I) S K ∧
        IsHeatKernelSmooth (I := I) (RealTimeInterval.closed a b hab.le) K

/-- Black box 7 (compact-interval existence axiom; **UNSIGNED**): existence of a smooth two-point
conjugate heat kernel on any closed Ricci flow over a compact time interval `[a, b]`, `a < b`.

Field-by-field attribution (see module docstring for full details):
- Forward fundamental solution at fixed initial time: Carfora–Romano, Ann. Sc. Norm. Super. Pisa
  (5) 8 (2009), Thm. A.1 p. 717 (= arXiv:0710.3342v4, Thm. 7.1, `LinearRicciSNS.tex:1392-1406`).
- Forward + conjugate equations, initial + terminal delta limits, and slicewise `(y, s)`
  smoothness: Bamler, arXiv:2008.07093v3, §2.3 (`HK08-arxiv-3.tex:349-366`).
- Full joint smoothness `jointSmooth_all` in `((t, x), (s, y))` on `{s < t}`: not stated in
  `sources/Carfora` or `sources/BamEntropy`; standard references are C. M. Guenther, *The
  fundamental solution on manifolds with time-dependent metrics*, J. Geom. Anal. 12 (2002),
  425–436, and B. Chow et al., *The Ricci Flow: Techniques and Applications. Part III*, AMS
  MSM 163 (2010), Chapter 24 ("Heat Kernel for Evolving Metrics") — neither text is on disk in
  `sources/` yet (see `the project notes` Q5), so BB7 remains **UNSIGNED**. -/
axiom heatKernel_exists_compact [CompactSpace M] [BoundarylessManifold I M] :
    HeatKernelExistsCompactStatement (E := E) (H := H) (I := I) (M := M)

/-- A heat kernel on `D` restricts to a heat kernel on any subinterval `D' ⊆ D`. -/
theorem heatKernel_mono
    {D D' : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {K : M → ℝ → M → ℝ → ℝ}
    (hK : IsHeatKernel (I := I) S K)
    (hcar : D'.carrier ⊆ D.carrier) (_hreg : D'.regular ⊆ D.regular) :
    IsHeatKernel (I := I) (S.timeRestrict D') K where
  sliceSmooth_left y s hs t ht hst := hK.sliceSmooth_left y s (hcar hs) t (hcar ht) hst
  sliceSmooth_right x t ht s hs hst := hK.sliceSmooth_right x t (hcar ht) s (hcar hs) hst
  heat_eq y s hs t ht hst x := (hK.heat_eq y s (hcar hs) t (hcar ht) hst x).mono hcar
  heat_initial y s hs φ hφ :=
    (hK.heat_initial y s (hcar hs) φ hφ).mono_left
      (nhdsWithin_mono _ fun _ hq => ⟨hcar hq.1, hq.2⟩)
  conj_heat_eq x t ht s hs hst y := (hK.conj_heat_eq x t (hcar ht) s (hcar hs) hst y).mono hcar
  conj_heat_terminal x t ht φ hφ :=
    (hK.conj_heat_terminal x t (hcar ht) φ hφ).mono_left
      (nhdsWithin_mono _ fun _ hq => ⟨hcar hq.1, hq.2⟩)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I (⊤ : ℕ∞) M]
    [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M] in
/-- Joint smoothness of a heat kernel restricts to any subinterval. -/
theorem heatKernelSmooth_mono
    {D D' : RealTimeInterval}
    {K : M → ℝ → M → ℝ → ℝ}
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hcar : D'.carrier ⊆ D.carrier) (hreg : D'.regular ⊆ D.regular) :
    IsHeatKernelSmooth (I := I) D' K where
  jointSmooth_left y s hs :=
    (hsm.jointSmooth_left y s (hcar hs)).mono
      (Set.prod_mono (fun _ hx => ⟨hreg hx.1, hx.2⟩) (fun _ h => h))
  jointCont_left y s hs :=
    (hsm.jointCont_left y s (hcar hs)).mono
      (Set.prod_mono (fun _ hx => ⟨hcar hx.1, hx.2⟩) (fun _ h => h))
  jointSmooth_right x t ht :=
    (hsm.jointSmooth_right x t (hcar ht)).mono
      (Set.prod_mono (fun _ hx => ⟨hreg hx.1, hx.2⟩) (fun _ h => h))
  jointCont_right x t ht :=
    (hsm.jointCont_right x t (hcar ht)).mono
      (Set.prod_mono (fun _ hx => ⟨hcar hx.1, hx.2⟩) (fun _ h => h))
  jointSmooth_all := hsm.jointSmooth_all.mono fun _ hp =>
    ⟨hreg hp.1, hreg hp.2.1, hp.2.2⟩

/-- The carrier of a compact subinterval `[a, b]` of a genuine interval `D` is contained in
`D.carrier`. -/
theorem closed_carrier_subset {D : RealTimeInterval} (hD : D.IsGenuine) {a b : ℝ}
    (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a ≤ b) :
    (RealTimeInterval.closed a b hab).carrier ⊆ D.carrier := by
  intro z hz
  exact hD.ordConnected.out ha hb hz

/-- The regular times of a compact subinterval `[a, b]` of a genuine interval `D` are contained in
`D.regular`. -/
theorem closed_regular_subset {D : RealTimeInterval} (hD : D.IsGenuine) {a b : ℝ}
    (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a ≤ b) :
    (RealTimeInterval.closed a b hab).regular ⊆ D.regular := by
  intro z hz
  have hz' : z ∈ Set.Ioo a b := hz
  have hsub : Set.Ioo a b ⊆ interior D.carrier :=
    interior_maximal (fun w hw =>
      hD.ordConnected.out ha hb ⟨le_of_lt hw.1, le_of_lt hw.2⟩) isOpen_Ioo
  have := hsub hz'
  simpa [hD.regular_eq] using this

/-- Uniqueness implies agreement of any two compact-interval heat kernels on a common
subinterval `[s, t]`: if `[s, t] ⊆ [a, b]`, then the kernel chosen on `[a, b]` and the kernel
chosen on `[s, t]` agree at every point `(x, t; y, s)`. -/
theorem heatKernel_sub_agree
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {a b : ℝ} (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a < b)
    {s t : ℝ} (_hs : s ∈ D.carrier) (_ht : t ∈ D.carrier) (hst : s < t)
    (hsab : s ∈ Set.Icc a b) (htab : t ∈ Set.Icc a b)
    (K K' : M → ℝ → M → ℝ → ℝ)
    (hK : IsHeatKernel (I := I) (S.timeRestrict (RealTimeInterval.closed a b hab.le)) K)
    (hsm : IsHeatKernelSmooth (I := I) (RealTimeInterval.closed a b hab.le) K)
    (hK' : IsHeatKernel (I := I) (S.timeRestrict (RealTimeInterval.closed s t hst.le)) K')
    (hsm' : IsHeatKernelSmooth (I := I) (RealTimeInterval.closed s t hst.le) K')
    (x y : M) :
    K' x t y s = K x t y s := by
  let Dab : RealTimeInterval := RealTimeInterval.closed a b hab.le
  let Dst : RealTimeInterval := RealTimeInterval.closed s t hst.le
  have hDst : Dst.IsGenuine := RealTimeInterval.closed_isGenuine hst
  have hcar : Dst.carrier ⊆ Dab.carrier := by
    intro z hz
    exact ⟨le_trans hsab.1 hz.1, le_trans hz.2 htab.2⟩
  have hreg : Dst.regular ⊆ Dab.regular := by
    intro z hz
    exact ⟨lt_of_le_of_lt hsab.1 hz.1, lt_of_lt_of_le hz.2 htab.2⟩
  have hKmono : IsHeatKernel (I := I) ((S.timeRestrict Dab).timeRestrict Dst) K :=
    heatKernel_mono hK hcar hreg
  have hsmmono : IsHeatKernelSmooth (I := I) Dst K := heatKernelSmooth_mono hsm hcar hreg
  have hSab : IsSolutionOn (I := I) (S.timeRestrict Dab) :=
    isSolutionOn_timeRestrict (S := S) hS
      (closed_carrier_subset hD ha hb hab.le)
      (closed_regular_subset hD ha hb hab.le)
  have hSst : IsSolutionOn (I := I) ((S.timeRestrict Dab).timeRestrict Dst) :=
    isSolutionOn_timeRestrict (S := S.timeRestrict Dab) hSab hcar hreg
  have hts : t ∈ Dst.carrier := ⟨hst.le, le_rfl⟩
  have hss : s ∈ Dst.carrier := ⟨le_rfl, hst.le⟩
  exact heatKernel_unique hDst hSst hKmono hsmmono hK' hsm' x hts y hss hst

/-- The compact-interval heat kernel chosen on `[a, b] ⊆ D.carrier`, for a fixed genuine interval
`D`, solution `S`, and solution proof `hS`. -/
noncomputable def compactKernel
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (a b : ℝ) (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a < b) :
    M → ℝ → M → ℝ → ℝ :=
  Classical.choose
    (heatKernel_exists_compact (E := E) (H := H) (I := I) (M := M) a b hab
      (S.timeRestrict (RealTimeInterval.closed a b hab.le))
      (isSolutionOn_timeRestrict hS
        (closed_carrier_subset hD ha hb hab.le)
        (closed_regular_subset hD ha hb hab.le)))

/-- Specification of `compactKernel`: it is a smooth heat kernel on `[a, b]`. -/
theorem compactKernel_spec
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (a b : ℝ) (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a < b) :
    IsHeatKernel (I := I) (S.timeRestrict (RealTimeInterval.closed a b hab.le))
        (compactKernel hD hS a b ha hb hab) ∧
      IsHeatKernelSmooth (I := I) (RealTimeInterval.closed a b hab.le)
        (compactKernel hD hS a b ha hb hab) :=
  Classical.choose_spec
    (heatKernel_exists_compact (E := E) (H := H) (I := I) (M := M) a b hab
      (S.timeRestrict (RealTimeInterval.closed a b hab.le))
      (isSolutionOn_timeRestrict hS
        (closed_carrier_subset hD ha hb hab.le)
        (closed_regular_subset hD ha hb hab.le)))

/-- Compact-interval kernels agree on a common subinterval: for `[s, t] ⊆ [a, b]`, the kernel
chosen on `[s, t]` and the kernel chosen on `[a, b]` agree at `(x, t; y, s)`. -/
theorem compactKernel_agree
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {a b : ℝ} (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a < b)
    {s t : ℝ} (hs : s ∈ D.carrier) (ht : t ∈ D.carrier) (hst : s < t)
    (hsab : s ∈ Set.Icc a b) (htab : t ∈ Set.Icc a b) (x y : M) :
    compactKernel hD hS s t hs ht hst x t y s =
      compactKernel hD hS a b ha hb hab x t y s :=
  heatKernel_sub_agree hD hS ha hb hab hs ht hst hsab htab
    (compactKernel hD hS a b ha hb hab) (compactKernel hD hS s t hs ht hst)
    (compactKernel_spec hD hS a b ha hb hab).1
    (compactKernel_spec hD hS a b ha hb hab).2
    (compactKernel_spec hD hS s t hs ht hst).1
    (compactKernel_spec hD hS s t hs ht hst).2 x y

/-- The patched heat kernel on a genuine interval `D`: for `s < t` in `D.carrier` it uses the
compact-interval kernel on `[s, t]`, and it is zero elsewhere. -/
noncomputable def patchedHeatKernel
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S) :
    M → ℝ → M → ℝ → ℝ :=
  fun x t y s =>
    letI := Classical.propDecidable (s ∈ D.carrier ∧ t ∈ D.carrier ∧ s < t)
    if h : s ∈ D.carrier ∧ t ∈ D.carrier ∧ s < t then
      compactKernel hD hS s t h.1 h.2.1 h.2.2 x t y s
    else 0

/-- On any compact subinterval `[a, b] ⊆ D.carrier` and any `s < t` in `[a, b]`, the patched
kernel agrees with the compact-interval kernel chosen on `[a, b]`. -/
theorem patchedHeatKernel_eq_compactKernel
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {a b : ℝ} (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a < b)
    {s t : ℝ} (hsab : s ∈ Set.Icc a b) (htab : t ∈ Set.Icc a b) (hst : s < t)
    (x y : M) :
    patchedHeatKernel hD hS x t y s = compactKernel hD hS a b ha hb hab x t y s := by
  have hs : s ∈ D.carrier := closed_carrier_subset hD ha hb hab.le hsab
  have ht : t ∈ D.carrier := closed_carrier_subset hD ha hb hab.le htab
  rw [patchedHeatKernel, dite_eq_left ⟨hs, ht, hst⟩]
  exact heatKernel_sub_agree hD hS ha hb hab hs ht hst hsab htab
    (compactKernel hD hS a b ha hb hab) (compactKernel hD hS s t hs ht hst)
    (compactKernel_spec hD hS a b ha hb hab).1
    (compactKernel_spec hD hS a b ha hb hab).2
    (compactKernel_spec hD hS s t hs ht hst).1
    (compactKernel_spec hD hS s t hs ht hst).2 x y

/-- Left spatial slices of the patched kernel are smooth. -/
theorem patched_sliceSmooth_left
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (y : M) {s : ℝ} (hs : s ∈ D.carrier) {t : ℝ} (ht : t ∈ D.carrier) (hst : s < t) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => patchedHeatKernel hD hS x t y s) := by
  have h := (compactKernel_spec hD hS s t hs ht hst).1.sliceSmooth_left
    y s ⟨le_rfl, hst.le⟩ t ⟨hst.le, le_rfl⟩ hst
  exact h.congr fun x =>
    patchedHeatKernel_eq_compactKernel hD hS hs ht hst
      ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst x y

/-- Right spatial slices of the patched kernel are smooth. -/
theorem patched_sliceSmooth_right
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (x : M) {t : ℝ} (ht : t ∈ D.carrier) {s : ℝ} (hs : s ∈ D.carrier) (hst : s < t) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => patchedHeatKernel hD hS x t y s) := by
  have h := (compactKernel_spec hD hS s t hs ht hst).1.sliceSmooth_right
    x t ⟨hst.le, le_rfl⟩ s ⟨le_rfl, hst.le⟩ hst
  exact h.congr fun y =>
    patchedHeatKernel_eq_compactKernel hD hS hs ht hst
      ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst x y

/-- A regular time is an interior point of the carrier, hence the carrier is a neighbourhood. -/
theorem carrier_mem_nhds_of_mem_regular
    {D : RealTimeInterval} (_hD : D.IsGenuine) {t : ℝ} (ht : t ∈ D.regular) :
    D.carrier ∈ 𝓝 t :=
  mem_of_superset (D.regular_isOpen.mem_nhds ht) D.regular_subset

/-- Every regular time has a strictly later time in the carrier. -/
theorem exists_gt_of_mem_regular
    {D : RealTimeInterval} (hD : D.IsGenuine) {t : ℝ} (ht : t ∈ D.regular) :
    ∃ b ∈ D.carrier, t < b := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (carrier_mem_nhds_of_mem_regular hD ht)
  refine ⟨t + ε / 2, hsub ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Every regular time has a strictly earlier time in the carrier. -/
theorem exists_lt_of_mem_regular
    {D : RealTimeInterval} (hD : D.IsGenuine) {t : ℝ} (ht : t ∈ D.regular) :
    ∃ a ∈ D.carrier, a < t := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (carrier_mem_nhds_of_mem_regular hD ht)
  refine ⟨t - ε / 2, hsub ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- If `t ∈ D.carrier` has a predecessor `s < t` in the carrier and is not regular, then `t` is
the right endpoint of `D.carrier`. -/
theorem carrier_subset_Iic_of_not_regular
    {D : RealTimeInterval} (hD : D.IsGenuine) {s t : ℝ}
    (hs : s ∈ D.carrier) (_ht : t ∈ D.carrier) (hst : s < t) (htr : t ∉ D.regular) :
    D.carrier ⊆ Set.Iic t := by
  intro u hu
  by_contra hle
  have htu : t < u := lt_of_not_ge hle
  have hsub : Set.Ioo s u ⊆ D.carrier :=
    fun z hz => hD.ordConnected.out hs hu ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  have hinter : t ∈ interior D.carrier := interior_maximal hsub isOpen_Ioo ⟨hst, htu⟩
  exact htr (by simpa [hD.regular_eq] using hinter)

/-- If `s ∈ D.carrier` has a successor `s < t` in the carrier and is not regular, then `s` is
the left endpoint of `D.carrier`. -/
theorem carrier_subset_Ici_of_not_regular
    {D : RealTimeInterval} (hD : D.IsGenuine) {s t : ℝ}
    (_hs : s ∈ D.carrier) (ht : t ∈ D.carrier) (hst : s < t) (hsr : s ∉ D.regular) :
    D.carrier ⊆ Set.Ici s := by
  intro u hu
  by_contra hle
  have hus : u < s := lt_of_not_ge hle
  have hsub : Set.Ioo u t ⊆ D.carrier :=
    fun z hz => hD.ordConnected.out hu ht ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  have hinter : s ∈ interior D.carrier := interior_maximal hsub isOpen_Ioo ⟨hus, hst⟩
  exact hsr (by simpa [hD.regular_eq] using hinter)

/-- Two neighborhoods of a point are eventually equal on the punctured neighbourhood filter. -/
theorem eventuallyEq_nhds_compl_of_mem_nhds {x : ℝ} {U V : Set ℝ}
    (hU : U ∈ 𝓝 x) (hV : V ∈ 𝓝 x) : U =ᶠ[𝓝[{x}ᶜ] x] V := by
  refine Filter.eventuallyEq_of_mem (sdiff_mem_nhdsWithin_compl (inter_mem hU hV) {x}) ?_
  rintro z ⟨⟨hzU, hzV⟩, _⟩
  exact propext ⟨fun _ => hzV, fun _ => hzU⟩

/-- At a non-regular right endpoint `t` with predecessor `s`, the carrier agrees with `[s, t]`
on a punctured neighbourhood of `t`. -/
theorem carrier_eventuallyEq_Icc_of_not_regular_right
    {D : RealTimeInterval} (hD : D.IsGenuine) {s t : ℝ}
    (hs : s ∈ D.carrier) (ht : t ∈ D.carrier) (hst : s < t) (htr : t ∉ D.regular) :
    D.carrier =ᶠ[𝓝[{t}ᶜ] t] Set.Icc s t := by
  have hsub : D.carrier ⊆ Set.Iic t :=
    carrier_subset_Iic_of_not_regular hD hs ht hst htr
  refine Filter.eventuallyEq_of_mem
    (sdiff_mem_nhdsWithin_compl (Ioo_mem_nhds hst (show t < t + 1 by linarith)) {t}) ?_
  rintro z ⟨hzIoo, hzt⟩
  have hzt' : z ≠ t := hzt
  apply propext
  constructor
  · intro hzD
    exact ⟨le_of_lt hzIoo.1, le_of_lt (lt_of_le_of_ne (hsub hzD) hzt')⟩
  · intro hzIcc
    exact hD.ordConnected.out hs ht hzIcc

/-- At a non-regular left endpoint `s` with successor `t`, the carrier agrees with `[s, t]`
on a punctured neighbourhood of `s`. -/
theorem carrier_eventuallyEq_Icc_of_not_regular_left
    {D : RealTimeInterval} (hD : D.IsGenuine) {s t : ℝ}
    (hs : s ∈ D.carrier) (ht : t ∈ D.carrier) (hst : s < t) (hsr : s ∉ D.regular) :
    D.carrier =ᶠ[𝓝[{s}ᶜ] s] Set.Icc s t := by
  have hsub : D.carrier ⊆ Set.Ici s :=
    carrier_subset_Ici_of_not_regular hD hs ht hst hsr
  refine Filter.eventuallyEq_of_mem
    (sdiff_mem_nhdsWithin_compl (Ioo_mem_nhds (show s - 1 < s by linarith) hst) {s}) ?_
  rintro z ⟨hzIoo, hzs⟩
  have hzs' : z ≠ s := hzs
  apply propext
  constructor
  · intro hzD
    exact ⟨le_of_lt (lt_of_le_of_ne (hsub hzD) (Ne.symm hzs')), le_of_lt hzIoo.2⟩
  · intro hzIcc
    exact hD.ordConnected.out hs ht hzIcc

/-- The patched kernel satisfies the forward heat equation on `D.carrier`. -/
theorem patched_heat_eq
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (y : M) {s : ℝ} (hs : s ∈ D.carrier) {t : ℝ} (ht : t ∈ D.carrier) (hst : s < t)
    (x : M) :
    HasDerivWithinAt (fun t' => patchedHeatKernel hD hS x t' y s)
      (laplacianAt (I := I) (flowG (I := I) S) t
        (fun x' => patchedHeatKernel hD hS x' t y s) x) D.carrier t := by
  have hlap : (fun x' => patchedHeatKernel hD hS x' t y s)
      = fun x' => compactKernel hD hS s t hs ht hst x' t y s := by
    funext x'
    exact patchedHeatKernel_eq_compactKernel hD hS hs ht hst
      ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst x' y
  rw [hlap]
  by_cases htr : t ∈ D.regular
  · obtain ⟨b, hbD, htb⟩ := exists_gt_of_mem_regular hD htr
    have hstb : s < b := hst.trans htb
    have htIoo : t ∈ Set.Ioo s b := ⟨hst, htb⟩
    have hspec := (compactKernel_spec hD hS s b hs hbD hstb).1
    have hderiv : HasDerivAt
        (fun t' => compactKernel hD hS s b hs hbD hstb x t' y s)
        (laplacianAt (I := I) (flowG (I := I) (S.timeRestrict
          (RealTimeInterval.closed s b hstb.le))) t
          (fun x' => compactKernel hD hS s b hs hbD hstb x' t y s) x) t :=
      hspec.heat_eq_regular y ⟨le_rfl, hstb.le⟩ htIoo hst x
    have hderivS : HasDerivAt
        (fun t' => compactKernel hD hS s b hs hbD hstb x t' y s)
        (laplacianAt (I := I) (flowG (I := I) S) t
          (fun x' => compactKernel hD hS s b hs hbD hstb x' t y s) x) t := by
      simpa using hderiv
    have heq : (fun t' => patchedHeatKernel hD hS x t' y s) =ᶠ[𝓝 t]
        (fun t' => compactKernel hD hS s b hs hbD hstb x t' y s) := by
      have hU : D.carrier ∩ Set.Ioo s b ∈ 𝓝 t :=
        inter_mem (carrier_mem_nhds_of_mem_regular hD htr) (Ioo_mem_nhds hst htb)
      refine Filter.eventuallyEq_of_mem hU ?_
      rintro z ⟨hzD, hzIoo⟩
      exact patchedHeatKernel_eq_compactKernel (s := s) (t := z) hD hS hs hbD hstb
        ⟨le_rfl, hstb.le⟩ ⟨le_of_lt hzIoo.1, le_of_lt hzIoo.2⟩ hzIoo.1 x y
    have hlap_b : (fun x' => compactKernel hD hS s b hs hbD hstb x' t y s)
        = fun x' => compactKernel hD hS s t hs ht hst x' t y s := by
      funext x'
      exact (compactKernel_agree (a := s) (b := b) (s := s) (t := t)
        hD hS hs hbD hstb hs ht hst
        ⟨le_rfl, hstb.le⟩ ⟨hst.le, htb.le⟩ x' y).symm
    have hfinal : HasDerivWithinAt (fun t' => patchedHeatKernel hD hS x t' y s)
        (laplacianAt (I := I) (flowG (I := I) S) t
          (fun x' => compactKernel hD hS s b hs hbD hstb x' t y s) x) D.carrier t :=
      (hderivS.congr_of_eventuallyEq heq).hasDerivWithinAt
    rw [hlap_b] at hfinal
    exact hfinal
  · have hsub : D.carrier ⊆ Set.Iic t :=
      carrier_subset_Iic_of_not_regular hD hs ht hst htr
    have hspec := (compactKernel_spec hD hS s t hs ht hst).1
    have hderiv := hspec.heat_eq y s ⟨le_rfl, hst.le⟩ t ⟨hst.le, le_rfl⟩ hst x
    have hset : D.carrier =ᶠ[𝓝[{t}ᶜ] t]
        (RealTimeInterval.closed s t hst.le).carrier := by
      simpa [RealTimeInterval.closed] using
        carrier_eventuallyEq_Icc_of_not_regular_right hD hs ht hst htr
    have hderiv' : HasDerivWithinAt
        (fun t' => compactKernel hD hS s t hs ht hst x t' y s)
        (laplacianAt (I := I) (flowG (I := I) S) t
          (fun x' => compactKernel hD hS s t hs ht hst x' t y s) x) D.carrier t := by
      have h := (hasDerivWithinAt_congr_set' t hset).mpr hderiv
      simpa using h
    have heq : (fun t' => patchedHeatKernel hD hS x t' y s) =ᶠ[𝓝[D.carrier] t]
        (fun t' => compactKernel hD hS s t hs ht hst x t' y s) := by
      have hU : D.carrier ∩ Set.Ioi s ∈ 𝓝[D.carrier] t :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Set.Ioi s, Ioi_mem_nhds hst, fun z hz => ⟨hz.2, hz.1⟩⟩
      refine Filter.eventuallyEq_of_mem hU ?_
      rintro z ⟨hzD, hzs⟩
      exact patchedHeatKernel_eq_compactKernel (s := s) (t := z) hD hS hs ht hst
        ⟨le_rfl, hst.le⟩ ⟨le_of_lt hzs, hsub hzD⟩ hzs x y
    exact hderiv'.congr_of_eventuallyEq_of_mem heq ht

/-- The patched kernel satisfies the conjugate heat equation on `D.carrier`. -/
theorem patched_conj_heat_eq
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (x : M) {t : ℝ} (ht : t ∈ D.carrier) {s : ℝ} (hs : s ∈ D.carrier) (hst : s < t)
    (y : M) :
    HasDerivWithinAt (fun s' => patchedHeatKernel hD hS x t y s')
      (-laplacianAt (I := I) (flowG (I := I) S) s
          (fun y' => patchedHeatKernel hD hS x t y' s) y +
        S.scalar s y * patchedHeatKernel hD hS x t y s) D.carrier s := by
  have hlap : (fun y' => patchedHeatKernel hD hS x t y' s)
      = fun y' => compactKernel hD hS s t hs ht hst x t y' s := by
    funext y'
    exact patchedHeatKernel_eq_compactKernel hD hS hs ht hst
      ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst x y'
  rw [hlap]
  rw [patchedHeatKernel_eq_compactKernel hD hS hs ht hst
    ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst x y]
  by_cases hsr : s ∈ D.regular
  · obtain ⟨a, haD, has⟩ := exists_lt_of_mem_regular hD hsr
    have hast : a < t := has.trans hst
    have hsIoo : s ∈ Set.Ioo a t := ⟨has, hst⟩
    have hspec := (compactKernel_spec hD hS a t haD ht hast).1
    have hderiv : HasDerivAt
        (fun s' => compactKernel hD hS a t haD ht hast x t y s')
        (-laplacianAt (I := I) (flowG (I := I) (S.timeRestrict
          (RealTimeInterval.closed a t hast.le))) s
          (fun y' => compactKernel hD hS a t haD ht hast x t y' s) y +
        (S.timeRestrict (RealTimeInterval.closed a t hast.le)).scalar s y *
          compactKernel hD hS a t haD ht hast x t y s) s :=
      hspec.conj_heat_eq_regular x ⟨hast.le, le_rfl⟩ hsIoo hst y
    have hderivS : HasDerivAt
        (fun s' => compactKernel hD hS a t haD ht hast x t y s')
        (-laplacianAt (I := I) (flowG (I := I) S) s
          (fun y' => compactKernel hD hS a t haD ht hast x t y' s) y +
        S.scalar s y * compactKernel hD hS a t haD ht hast x t y s) s := by
      simpa using hderiv
    have heq : (fun s' => patchedHeatKernel hD hS x t y s') =ᶠ[𝓝 s]
        (fun s' => compactKernel hD hS a t haD ht hast x t y s') := by
      have hU : D.carrier ∩ Set.Ioo a t ∈ 𝓝 s :=
        inter_mem (carrier_mem_nhds_of_mem_regular hD hsr) (Ioo_mem_nhds has hst)
      refine Filter.eventuallyEq_of_mem hU ?_
      rintro z ⟨hzD, hzIoo⟩
      exact patchedHeatKernel_eq_compactKernel (s := z) (t := t) hD hS haD ht hast
        ⟨le_of_lt hzIoo.1, le_of_lt hzIoo.2⟩ ⟨hast.le, le_rfl⟩ hzIoo.2 x y
    have hlap_a : (fun y' => compactKernel hD hS a t haD ht hast x t y' s)
        = fun y' => compactKernel hD hS s t hs ht hst x t y' s := by
      funext y'
      exact (compactKernel_agree (a := a) (b := t) (s := s) (t := t)
        hD hS haD ht hast hs ht hst
        ⟨le_of_lt has, hst.le⟩ ⟨hast.le, le_rfl⟩ x y').symm
    have hpoint : compactKernel hD hS a t haD ht hast x t y s
        = compactKernel hD hS s t hs ht hst x t y s :=
      (compactKernel_agree (a := a) (b := t) (s := s) (t := t)
        hD hS haD ht hast hs ht hst
        ⟨le_of_lt has, hst.le⟩ ⟨hast.le, le_rfl⟩ x y).symm
    have hfinal : HasDerivWithinAt (fun s' => patchedHeatKernel hD hS x t y s')
        (-laplacianAt (I := I) (flowG (I := I) S) s
            (fun y' => compactKernel hD hS a t haD ht hast x t y' s) y +
          S.scalar s y * compactKernel hD hS a t haD ht hast x t y s) D.carrier s :=
      (hderivS.congr_of_eventuallyEq heq).hasDerivWithinAt
    rw [hlap_a, hpoint] at hfinal
    exact hfinal
  · have hsub : D.carrier ⊆ Set.Ici s :=
      carrier_subset_Ici_of_not_regular hD hs ht hst hsr
    have hspec := (compactKernel_spec hD hS s t hs ht hst).1
    have hderiv := hspec.conj_heat_eq x t ⟨hst.le, le_rfl⟩ s ⟨le_rfl, hst.le⟩ hst y
    have hset : D.carrier =ᶠ[𝓝[{s}ᶜ] s]
        (RealTimeInterval.closed s t hst.le).carrier := by
      simpa [RealTimeInterval.closed] using
        carrier_eventuallyEq_Icc_of_not_regular_left hD hs ht hst hsr
    have hderiv' : HasDerivWithinAt
        (fun s' => compactKernel hD hS s t hs ht hst x t y s')
        (-laplacianAt (I := I) (flowG (I := I) S) s
          (fun y' => compactKernel hD hS s t hs ht hst x t y' s) y +
        S.scalar s y * compactKernel hD hS s t hs ht hst x t y s) D.carrier s := by
      have h := (hasDerivWithinAt_congr_set' s hset).mpr hderiv
      simpa using h
    have heq : (fun s' => patchedHeatKernel hD hS x t y s') =ᶠ[𝓝[D.carrier] s]
        (fun s' => compactKernel hD hS s t hs ht hst x t y s') := by
      have hU : D.carrier ∩ Set.Iio t ∈ 𝓝[D.carrier] s :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Set.Iio t, Iio_mem_nhds hst, fun z hz => ⟨hz.2, hz.1⟩⟩
      refine Filter.eventuallyEq_of_mem hU ?_
      rintro z ⟨hzD, hzt⟩
      exact patchedHeatKernel_eq_compactKernel (s := z) (t := t) hD hS hs ht hst
        ⟨hsub hzD, le_of_lt hzt⟩ ⟨hst.le, le_rfl⟩ hzt x y
    exact hderiv'.congr_of_eventuallyEq_of_mem heq hs

/-- If `s < b` are both in the carrier, then `D.carrier ∩ (s, ∞)` agrees with `(s, b]` on a
neighbourhood of `s`. -/
theorem carrier_inter_Ioi_eventuallyEq_Ioc
    {D : RealTimeInterval} (hD : D.IsGenuine) {s b : ℝ}
    (hs : s ∈ D.carrier) (hb : b ∈ D.carrier) (hsb : s < b) :
    D.carrier ∩ Set.Ioi s =ᶠ[𝓝 s] Set.Ioc s b := by
  refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds (show s - 1 < s by linarith) hsb) ?_
  rintro z hz
  apply propext
  constructor
  · rintro ⟨hzD, hzs⟩
    exact ⟨hzs, le_of_lt hz.2⟩
  · rintro ⟨hzs, hzb⟩
    exact ⟨hD.ordConnected.out hs hb ⟨le_of_lt hzs, hzb⟩, hzs⟩

/-- The patched kernel has the correct initial limit at every `s ∈ D.carrier`. -/
theorem patched_heat_initial
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (y : M) {s : ℝ} (hs : s ∈ D.carrier) (φ : M → ℝ) (hφ : Continuous φ) :
    Tendsto (fun t => ∫ x, φ x * patchedHeatKernel hD hS x t y s
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))
      (𝓝[D.carrier ∩ Set.Ioi s] s) (𝓝 (φ y)) := by
  by_cases hex : ∃ b ∈ D.carrier, s < b
  · obtain ⟨b, hb, hsb⟩ := hex
    have hspec := (compactKernel_spec hD hS s b hs hb hsb).1
    have hinit : Tendsto (fun t => ∫ x, φ x * compactKernel hD hS s b hs hb hsb x t y s
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))
        (𝓝[Set.Ioc s b] s) (𝓝 (φ y)) := by
      have h := hspec.heat_initial y s ⟨le_rfl, hsb.le⟩ φ hφ
      rwa [show (RealTimeInterval.closed s b hsb.le).carrier ∩ Set.Ioi s = Set.Ioc s b by
        ext z
        simp only [RealTimeInterval.closed, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi,
          Set.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨le_of_lt h1, h2⟩, h1⟩] at h
    have hfilt : 𝓝[D.carrier ∩ Set.Ioi s] s = 𝓝[Set.Ioc s b] s :=
      nhdsWithin_eq_iff_eventuallyEqSet.mpr
        (carrier_inter_Ioi_eventuallyEq_Ioc hD hs hb hsb)
    rw [hfilt]
    refine Tendsto.congr' ?_ hinit
    have hU : Set.Ioo s b ∈ 𝓝[Set.Ioc s b] s :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Iio b, Iio_mem_nhds hsb, fun z hz => ⟨hz.2.1, hz.1⟩⟩
    refine Filter.eventuallyEq_of_mem hU ?_
    rintro t ⟨hst, htb⟩
    have hfun : (fun x => φ x * patchedHeatKernel hD hS x t y s)
        = fun x => φ x * compactKernel hD hS s b hs hb hsb x t y s := by
      funext x
      rw [patchedHeatKernel_eq_compactKernel (s := s) (t := t) hD hS hs hb hsb
        ⟨le_rfl, hsb.le⟩ ⟨hst.le, htb.le⟩ hst x y]
    simp only [hfun]
  · push Not at hex
    have hempty : D.carrier ∩ Set.Ioi s = ∅ := by
      ext z
      constructor
      · rintro ⟨hzD, hzs⟩
        exact absurd hzs (not_lt.mpr (hex z hzD))
      · intro hz
        exact absurd hz (by simp)
    rw [hempty, nhdsWithin_empty]
    exact tendsto_bot

/-- If `a < t` are both in the carrier, then `D.carrier ∩ (-∞, t)` agrees with `(a, t]` on a
neighbourhood of `t`. -/
theorem carrier_inter_Iio_eventuallyEq_Ico
    {D : RealTimeInterval} (hD : D.IsGenuine) {a t : ℝ}
    (ha : a ∈ D.carrier) (ht : t ∈ D.carrier) (hat : a < t) :
    D.carrier ∩ Set.Iio t =ᶠ[𝓝 t] Set.Ico a t := by
  refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hat (show t < t + 1 by linarith)) ?_
  rintro z hz
  apply propext
  constructor
  · rintro ⟨hzD, hzt⟩
    exact ⟨le_of_lt hz.1, hzt⟩
  · rintro ⟨haz, hzt⟩
    exact ⟨hD.ordConnected.out ha ht ⟨haz, le_of_lt hzt⟩, hzt⟩

/-- The patched kernel has the correct terminal limit at every `t ∈ D.carrier`. -/
theorem patched_conj_heat_terminal
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (x : M) {t : ℝ} (ht : t ∈ D.carrier) (φ : M → ℝ) (hφ : Continuous φ) :
    Tendsto (fun s => ∫ y, φ y * patchedHeatKernel hD hS x t y s
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))
      (𝓝[D.carrier ∩ Set.Iio t] t) (𝓝 (φ x)) := by
  by_cases hex : ∃ a ∈ D.carrier, a < t
  · obtain ⟨a, ha, hat⟩ := hex
    have hspec := (compactKernel_spec hD hS a t ha ht hat).1
    have hterm : Tendsto (fun s => ∫ y, φ y * compactKernel hD hS a t ha ht hat x t y s
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))
        (𝓝[Set.Ico a t] t) (𝓝 (φ x)) := by
      have h := hspec.conj_heat_terminal x t ⟨hat.le, le_rfl⟩ φ hφ
      rwa [show (RealTimeInterval.closed a t hat.le).carrier ∩ Set.Iio t = Set.Ico a t by
        ext z
        simp only [RealTimeInterval.closed, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio,
          Set.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, le_of_lt h2⟩, h2⟩] at h
    have hfilt : 𝓝[D.carrier ∩ Set.Iio t] t = 𝓝[Set.Ico a t] t :=
      nhdsWithin_eq_iff_eventuallyEqSet.mpr
        (carrier_inter_Iio_eventuallyEq_Ico hD ha ht hat)
    rw [hfilt]
    refine Tendsto.congr' ?_ hterm
    have hU : Set.Ioo a t ∈ 𝓝[Set.Ico a t] t :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Ioo a (t + 1), Ioo_mem_nhds hat (show t < t + 1 by linarith),
          fun z hz => ⟨hz.1.1, hz.2.2⟩⟩
    refine Filter.eventuallyEq_of_mem hU ?_
    rintro s ⟨hsa, hst⟩
    have hfun : (fun y => φ y * patchedHeatKernel hD hS x t y s)
        = fun y => φ y * compactKernel hD hS a t ha ht hat x t y s := by
      funext y
      rw [patchedHeatKernel_eq_compactKernel (s := s) (t := t) hD hS ha ht hat
        ⟨le_of_lt hsa, le_of_lt hst⟩ ⟨hat.le, le_rfl⟩ hst x y]
    simp only [hfun]
  · push Not at hex
    have hempty : D.carrier ∩ Set.Iio t = ∅ := by
      ext z
      constructor
      · rintro ⟨hzD, hzt⟩
        exact absurd hzt (not_lt.mpr (hex z hzD))
      · intro hz
        exact absurd hz (by simp)
    rw [hempty, nhdsWithin_empty]
    exact tendsto_bot

/-- Joint smoothness of the patched kernel in `(t, x)` for fixed `(y, s)`. -/
theorem patched_jointSmooth_left
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (y : M) {s : ℝ} (hs : s ∈ D.carrier) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => patchedHeatKernel hD hS q.2 q.1 y s)
      ((D.regular ∩ Set.Ioi s) ×ˢ Set.univ) := by
  refine contMDiffOn_of_locally_contMDiffOn ?_
  rintro ⟨t, x⟩ ⟨⟨htreg, hst⟩, _⟩
  change t ∈ D.regular at htreg
  change s < t at hst
  obtain ⟨b, hb, htb⟩ := exists_gt_of_mem_regular hD htreg
  change t < b at htb
  have hstb : s < b := hst.trans htb
  have hspec := (compactKernel_spec hD hS s b hs hb hstb).2
  refine ⟨Set.Ioo ((s + t) / 2) b ×ˢ Set.univ, isOpen_Ioo.prod isOpen_univ,
    ⟨⟨by linarith, htb⟩, Set.mem_univ x⟩, ?_⟩
  refine ContMDiffOn.congr_mono
    (hspec.jointSmooth_left y s ⟨le_rfl, hstb.le⟩) ?_ ?_
  · rintro ⟨t', x'⟩ ⟨⟨⟨ht'reg, hst'⟩, _⟩, ht'u⟩
    have ht'u1 : (s + t) / 2 < t' := by simpa using ht'u.1.1
    have ht'u2 : t' < b := by simpa using ht'u.1.2
    have hst'' : s < t' := by linarith
    exact patchedHeatKernel_eq_compactKernel (s := s) (t := t') hD hS hs hb hstb
      ⟨le_rfl, hstb.le⟩ ⟨hst''.le, ht'u2.le⟩ hst'' x' y
  · rintro ⟨t', x'⟩ ⟨⟨⟨ht'reg, hst'⟩, _⟩, ht'u⟩
    have ht'u1 : (s + t) / 2 < t' := by simpa using ht'u.1.1
    have ht'u2 : t' < b := by simpa using ht'u.1.2
    have hst'' : s < t' := by linarith
    exact ⟨⟨⟨hst'', ht'u2⟩, hst''⟩, Set.mem_univ x'⟩

/-- Joint continuity of the patched kernel in `(t, x)` for fixed `(y, s)`. -/
theorem patched_jointCont_left
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (y : M) {s : ℝ} (hs : s ∈ D.carrier) :
    ContinuousOn (fun q : ℝ × M => patchedHeatKernel hD hS q.2 q.1 y s)
      ((D.carrier ∩ Set.Ioi s) ×ˢ Set.univ) := by
  refine continuousOn_of_locally_continuousOn ?_
  rintro ⟨t, x⟩ ⟨⟨htD, hst⟩, _⟩
  change t ∈ D.carrier at htD
  change s < t at hst
  by_cases hex : ∃ b ∈ D.carrier, t < b
  · obtain ⟨b, hb, htb⟩ := hex
    have hstb : s < b := hst.trans htb
    have hspec := (compactKernel_spec hD hS s b hs hb hstb).2
    refine ⟨Set.Ioo ((s + t) / 2) b ×ˢ Set.univ, isOpen_Ioo.prod isOpen_univ,
      ⟨⟨by linarith, htb⟩, Set.mem_univ x⟩, ?_⟩
    refine ContinuousOn.congr_mono
      (hspec.jointCont_left y s ⟨le_rfl, hstb.le⟩) ?_ ?_
    · rintro ⟨t', x'⟩ ⟨⟨⟨ht'D, hst'⟩, _⟩, ht'u⟩
      have ht'u1 : (s + t) / 2 < t' := by simpa using ht'u.1.1
      have ht'u2 : t' < b := by simpa using ht'u.1.2
      have hst'' : s < t' := by linarith
      exact patchedHeatKernel_eq_compactKernel (s := s) (t := t') hD hS hs hb hstb
        ⟨le_rfl, hstb.le⟩ ⟨hst''.le, ht'u2.le⟩ hst'' x' y
    · rintro ⟨t', x'⟩ ⟨⟨⟨ht'D, hst'⟩, _⟩, ht'u⟩
      have ht'u1 : (s + t) / 2 < t' := by simpa using ht'u.1.1
      have ht'u2 : t' < b := by simpa using ht'u.1.2
      have hst'' : s < t' := by linarith
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Set.mem_univ x'⟩
      · simpa using hst''.le
      · simpa using ht'u2.le
      · simpa using hst''
  · push Not at hex
    have hsub : D.carrier ⊆ Set.Iic t := fun z hz => hex z hz
    have hspec := (compactKernel_spec hD hS s t hs htD hst).2
    refine ⟨Set.Ioi s ×ˢ Set.univ, isOpen_Ioi.prod isOpen_univ,
      ⟨hst, Set.mem_univ x⟩, ?_⟩
    refine ContinuousOn.congr_mono
      (hspec.jointCont_left y s ⟨le_rfl, hst.le⟩) ?_ ?_
    · rintro ⟨t', x'⟩ ⟨⟨⟨ht'D, hst'⟩, _⟩, ht'u⟩
      change t' ∈ D.carrier at ht'D
      change s < t' at hst'
      exact patchedHeatKernel_eq_compactKernel (s := s) (t := t') hD hS hs htD hst
        ⟨le_rfl, hst.le⟩ ⟨hst'.le, hsub ht'D⟩ hst' x' y
    · rintro ⟨t', x'⟩ ⟨⟨⟨ht'D, hst'⟩, _⟩, ht'u⟩
      change t' ∈ D.carrier at ht'D
      change s < t' at hst'
      refine ⟨⟨?_, ?_⟩, Set.mem_univ x'⟩
      · exact ⟨by simpa using hst'.le, by simpa using hsub ht'D⟩
      · simpa using hst'

/-- Joint smoothness of the patched kernel in `(s, y)` for fixed `(x, t)`. -/
theorem patched_jointSmooth_right
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (x : M) {t : ℝ} (ht : t ∈ D.carrier) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => patchedHeatKernel hD hS x t q.2 q.1)
      ((D.regular ∩ Set.Iio t) ×ˢ Set.univ) := by
  refine contMDiffOn_of_locally_contMDiffOn ?_
  rintro ⟨s, y⟩ ⟨⟨hsreg, hst⟩, _⟩
  change s ∈ D.regular at hsreg
  change s < t at hst
  obtain ⟨a, ha, has⟩ := exists_lt_of_mem_regular hD hsreg
  change a < s at has
  have hast : a < t := has.trans hst
  have hspec := (compactKernel_spec hD hS a t ha ht hast).2
  refine ⟨Set.Ioo a ((s + t) / 2) ×ˢ Set.univ, isOpen_Ioo.prod isOpen_univ,
    ⟨⟨has, by linarith⟩, Set.mem_univ y⟩, ?_⟩
  refine ContMDiffOn.congr_mono
    (hspec.jointSmooth_right x t ⟨hast.le, le_rfl⟩) ?_ ?_
  · rintro ⟨s', y'⟩ ⟨⟨⟨hs'reg, hs't⟩, _⟩, hs'u⟩
    have hs'u1 : a < s' := by simpa using hs'u.1.1
    have hs'u2 : s' < (s + t) / 2 := by simpa using hs'u.1.2
    have hs't' : s' < t := by linarith
    exact patchedHeatKernel_eq_compactKernel (s := s') (t := t) hD hS ha ht hast
      ⟨hs'u1.le, hs't'.le⟩ ⟨hast.le, le_rfl⟩ hs't' x y'
  · rintro ⟨s', y'⟩ ⟨⟨⟨hs'reg, hs't⟩, _⟩, hs'u⟩
    have hs'u1 : a < s' := by simpa using hs'u.1.1
    have hs'u2 : s' < (s + t) / 2 := by simpa using hs'u.1.2
    have hs't' : s' < t := by linarith
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Set.mem_univ y'⟩
    · simpa using hs'u1
    · simpa using hs't'
    · simpa using hs't'

/-- Joint continuity of the patched kernel in `(s, y)` for fixed `(x, t)`. -/
theorem patched_jointCont_right
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (x : M) {t : ℝ} (ht : t ∈ D.carrier) :
    ContinuousOn (fun q : ℝ × M => patchedHeatKernel hD hS x t q.2 q.1)
      ((D.carrier ∩ Set.Iio t) ×ˢ Set.univ) := by
  refine continuousOn_of_locally_continuousOn ?_
  rintro ⟨s, y⟩ ⟨⟨hsD, hst⟩, _⟩
  change s ∈ D.carrier at hsD
  change s < t at hst
  by_cases hex : ∃ a ∈ D.carrier, a < s
  · obtain ⟨a, ha, has⟩ := hex
    have hast : a < t := has.trans hst
    have hspec := (compactKernel_spec hD hS a t ha ht hast).2
    refine ⟨Set.Ioo a ((s + t) / 2) ×ˢ Set.univ, isOpen_Ioo.prod isOpen_univ,
      ⟨⟨has, by linarith⟩, Set.mem_univ y⟩, ?_⟩
    refine ContinuousOn.congr_mono
      (hspec.jointCont_right x t ⟨hast.le, le_rfl⟩) ?_ ?_
    · rintro ⟨s', y'⟩ ⟨⟨⟨hs'D, hs't⟩, _⟩, hs'u⟩
      have hs'u1 : a < s' := by simpa using hs'u.1.1
      have hs'u2 : s' < (s + t) / 2 := by simpa using hs'u.1.2
      have hs't' : s' < t := by linarith
      exact patchedHeatKernel_eq_compactKernel (s := s') (t := t) hD hS ha ht hast
        ⟨hs'u1.le, hs't'.le⟩ ⟨hast.le, le_rfl⟩ hs't' x y'
    · rintro ⟨s', y'⟩ ⟨⟨⟨hs'D, hs't⟩, _⟩, hs'u⟩
      have hs'u1 : a < s' := by simpa using hs'u.1.1
      have hs'u2 : s' < (s + t) / 2 := by simpa using hs'u.1.2
      have hs't' : s' < t := by linarith
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Set.mem_univ y'⟩
      · simpa using hs'u1.le
      · simpa using hs't'.le
      · simpa using hs't'
  · push Not at hex
    have hsub : D.carrier ⊆ Set.Ici s := fun z hz => hex z hz
    have hspec := (compactKernel_spec hD hS s t hsD ht hst).2
    refine ⟨Set.Iio t ×ˢ Set.univ, isOpen_Iio.prod isOpen_univ,
      ⟨hst, Set.mem_univ y⟩, ?_⟩
    refine ContinuousOn.congr_mono
      (hspec.jointCont_right x t ⟨hst.le, le_rfl⟩) ?_ ?_
    · rintro ⟨s', y'⟩ ⟨⟨⟨hs'D, hs't⟩, _⟩, hs'u⟩
      change s' ∈ D.carrier at hs'D
      change s' < t at hs't
      exact patchedHeatKernel_eq_compactKernel (s := s') (t := t) hD hS hsD ht hst
        ⟨hsub hs'D, hs't.le⟩ ⟨hst.le, le_rfl⟩ hs't x y'
    · rintro ⟨s', y'⟩ ⟨⟨⟨hs'D, hs't⟩, _⟩, hs'u⟩
      change s' ∈ D.carrier at hs'D
      change s' < t at hs't
      refine ⟨⟨?_, ?_⟩, Set.mem_univ y'⟩
      · exact ⟨by simpa using hsub hs'D, by simpa using hs't.le⟩
      · simpa using hs't

/-- Joint smoothness of the patched kernel in all four variables. -/
theorem patched_jointSmooth_all
    [CompactSpace M] [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × (ℝ × M) => patchedHeatKernel hD hS p.1.2 p.1.1 p.2.2 p.2.1)
      {p : (ℝ × M) × (ℝ × M) |
        p.2.1 ∈ D.regular ∧ p.1.1 ∈ D.regular ∧ p.2.1 < p.1.1} := by
  refine contMDiffOn_of_locally_contMDiffOn ?_
  rintro ⟨⟨t, x⟩, ⟨s, y⟩⟩ ⟨hreg_s, hreg_t, hst⟩
  obtain ⟨a, ha, has⟩ := exists_lt_of_mem_regular hD hreg_s
  obtain ⟨m, hsm, hmt⟩ := exists_between hst
  obtain ⟨b, hb, htb⟩ := exists_gt_of_mem_regular hD hreg_t
  have ham : a < m := has.trans hsm
  have hmtb : m < b := hmt.trans htb
  have hab : a < b := ham.trans hmtb
  have hspec := (compactKernel_spec hD hS a b ha hb hab).2
  refine ⟨(Set.Ioo m b ×ˢ Set.univ) ×ˢ (Set.Ioo a m ×ˢ Set.univ),
    (isOpen_Ioo.prod isOpen_univ).prod (isOpen_Ioo.prod isOpen_univ),
    ⟨⟨⟨hmt, htb⟩, Set.mem_univ x⟩, ⟨⟨has, hsm⟩, Set.mem_univ y⟩⟩, ?_⟩
  refine ContMDiffOn.congr_mono hspec.jointSmooth_all ?_ ?_
  · rintro ⟨⟨t', x'⟩, ⟨s', y'⟩⟩ ⟨⟨hreg_s', hreg_t', hs't'⟩, ⟨⟨ht'u, _⟩, ⟨hs'u, _⟩⟩⟩
    exact patchedHeatKernel_eq_compactKernel (s := s') (t := t') hD hS ha hb hab
      ⟨le_of_lt (by linarith [hs'u.1]), le_of_lt (by linarith [hs'u.2])⟩
      ⟨le_of_lt (by linarith [ht'u.1]), le_of_lt ht'u.2⟩ hs't' x' y'
  · rintro ⟨⟨t', x'⟩, ⟨s', y'⟩⟩ ⟨⟨hreg_s', hreg_t', hs't'⟩, ⟨⟨ht'u, _⟩, ⟨hs'u, _⟩⟩⟩
    exact ⟨⟨by linarith [hs'u.1], by linarith [hs'u.2]⟩,
      ⟨by linarith [ht'u.1], by linarith [ht'u.2]⟩, hs't'⟩

/-- Existence of a smooth conjugate heat kernel on any closed Ricci flow over a genuine time
interval, proved from compact-interval existence (`heatKernel_exists_compact`) by patching and
uniqueness. -/
theorem heatKernel_exists [CompactSpace M] [BoundarylessManifold I M] :
    HeatKernelExistsStatement (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS
  refine ⟨patchedHeatKernel hD hS, ?_, ?_⟩
  · exact
      { sliceSmooth_left := fun y s hs t ht hst =>
          patched_sliceSmooth_left hD hS y hs ht hst
        sliceSmooth_right := fun x t ht s hs hst =>
          patched_sliceSmooth_right hD hS x ht hs hst
        heat_eq := fun y s hs t ht hst x => patched_heat_eq hD hS y hs ht hst x
        heat_initial := fun y s hs φ hφ => patched_heat_initial hD hS y hs φ hφ
        conj_heat_eq := fun x t ht s hs hst y => patched_conj_heat_eq hD hS x ht hs hst y
        conj_heat_terminal := fun x t ht φ hφ =>
          patched_conj_heat_terminal hD hS x ht φ hφ }
  · exact
      { jointSmooth_left := fun y s hs => patched_jointSmooth_left hD hS y hs
        jointCont_left := fun y s hs => patched_jointCont_left hD hS y hs
        jointSmooth_right := fun x t ht => patched_jointSmooth_right hD hS x ht
        jointCont_right := fun x t ht => patched_jointCont_right hD hS x ht
        jointSmooth_all := patched_jointSmooth_all hD hS }

/-- Proved theorem (from `heatKernel_exists` plus the unconditional proofs of
`heatKernel_unitMass`, `heatKernel_semigroup`, and `heatKernel_unique` in
`DGExt/Geometry/Flow/RicciFlow/HeatKernel/Basic.lean`): existence, uniqueness, smoothness,
unit-mass, and semigroup properties of the conjugate heat kernel on any closed Ricci flow over a
genuine time interval. -/
theorem heatKernel_exists_unique [CompactSpace M] [BoundarylessManifold I M] :
    HeatKernelExistsUniqueStatement (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS
  obtain ⟨K, hK, hsm⟩ := heatKernel_exists (E := E) (H := H) (I := I) (M := M) D hD S hS
  exact ⟨K, hK, hsm,
    heatKernel_unitMass hD hS hK hsm,
    heatKernel_semigroup hD hS hK hsm,
    fun K' hK' hsm' x t ht y s hs hst =>
      heatKernel_unique hD hS hK hsm hK' hsm' x ht y hs hst⟩

end GenericTypeI.Blackbox
