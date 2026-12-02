import OMAReductions.R_Erdos99_erdos_99_R3

-- Problem: Erdős Problem 99 (Step R3.H1)
-- Credit: @Stratkoss

/-!
# Planar Triangle-Free Euler Edge Bound for Erdős Problem 99 (`Erdos99.erdos_99.R3.H1`)

Credit: `@Stratkoss` (building on the square-grid planar drawing discretization and face-potential
duality framework of `@JaviSoto` in `Erdos105.erdos_105.variants.beck_szemeredi_trotter`).

Proves `OMA.R_Erdos99_erdos_99_R3.H1`: for every `n >= 3` and every `1`-separated `n`-point set
`A` in `ℝ²` without unit equilateral triangles, the number of ordered unit-distance pairs is at
most `4 * n - 8` (`2 * n - 4` undirected unit edges).
-/

open Set Filter Topology Matrix Module EuclideanGeometry
open scoped BigOperators EuclideanGeometry Classical

section

namespace Erdos99H1Grid

def squareGrid : SimpleGraph (ℤ × ℤ) where
  Adj v w := (v.1 = w.1 ∧ |v.2 - w.2| = 1) ∨ (v.2 = w.2 ∧ |v.1 - w.1| = 1)
  symm := ⟨by
    intro v w h
    rcases h with ⟨h, k⟩ | ⟨h, k⟩
    · exact Or.inl ⟨h.symm, (abs_sub_comm _ _).trans k⟩
    · exact Or.inr ⟨h.symm, (abs_sub_comm _ _).trans k⟩⟩
  loopless := ⟨by intro v; simp⟩

noncomputable def snap (p : ℝ × ℝ) : ℤ × ℤ := (⌊p.1⌋, ⌊p.2⌋)

def pixel (p : ℝ × ℝ) : Set (ℤ × ℤ) :=
  {v | |v.1 - (snap p).1| ≤ 1 ∧ |v.2 - (snap p).2| ≤ 1}

def raster (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) := {v | ∃ p ∈ K, v ∈ pixel p}

lemma snap_mem (p : ℝ × ℝ) : snap p ∈ pixel p := by simp [pixel]

lemma floor_close {a b : ℝ} (hab : |a - b| < 1) : |⌊a⌋ - ⌊b⌋| ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hab
  have h₃ := Int.floor_le a
  have h₄ := Int.floor_le b
  have h₅ := Int.lt_floor_add_one a
  have h₆ := Int.lt_floor_add_one b
  have h₇ : (⌊a⌋ : ℝ) < (⌊b⌋ : ℝ) + 2 := by linarith
  have h₈ : (⌊b⌋ : ℝ) < (⌊a⌋ : ℝ) + 2 := by linarith
  have h₉ : ⌊a⌋ < ⌊b⌋ + 2 := by exact_mod_cast h₇
  have h₁₀ : ⌊b⌋ < ⌊a⌋ + 2 := by exact_mod_cast h₈
  rw [abs_le]
  omega

lemma snap_mem_of_close {p q : ℝ × ℝ} (h : dist q p < 1) : snap q ∈ pixel p := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  exact ⟨floor_close h.1, floor_close h.2⟩

lemma pixel_reachable {S : Set (ℤ × ℤ)} {p : ℝ × ℝ} (hS : pixel p ⊆ S)
    {v : ℤ × ℤ} (hv : v ∈ pixel p) :
    (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨v, hS hv⟩ := by
  obtain ⟨hx, hy⟩ := hv
  let m : ℤ × ℤ := (v.1, (snap p).2)
  have hm : m ∈ pixel p := ⟨hx, by simp [m]⟩
  have h₁ : (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨m, hS hm⟩ := by
    by_cases h : v.1 = (snap p).1
    · have he : (⟨snap p, hS (snap_mem p)⟩ : S) = ⟨m, hS hm⟩ :=
        Subtype.ext (Prod.ext h.symm rfl)
      rw [he]
    · apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.induce_adj]
      apply Or.inr
      have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
      exact ⟨rfl, by rw [abs_sub_comm]; change |v.1 - (snap p).1| = 1; omega⟩
  apply h₁.trans
  by_cases h : v.2 = (snap p).2
  · have he : (⟨m, hS hm⟩ : S) = ⟨v, hS ⟨hx, hy⟩⟩ := Subtype.ext (Prod.ext rfl h.symm)
    rw [he]
  · apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj]
    apply Or.inl
    have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
    exact ⟨rfl, by rw [abs_sub_comm]; change |v.2 - (snap p).2| = 1; omega⟩

lemma raster_preconnected {K : Set (ℝ × ℝ)} (hK : IsPreconnected K) :
    (squareGrid.induce (raster K)).Preconnected := by
  let toVertex (p : K) : raster K := ⟨snap p.val, p.val, p.property, snap_mem _⟩
  have sameComponent (p q : K) (h : dist q.val p.val < 1) :
      (squareGrid.induce (raster K)).Reachable (toVertex p) (toVertex q) :=
    pixel_reachable (S := raster K) (p := p.val) (fun _ hv => ⟨p.val, p.property, hv⟩)
      (snap_mem_of_close h)
  intro a b
  obtain ⟨x, hx, hax⟩ := a.property
  obtain ⟨y, hy, hby⟩ := b.property
  let P (z : K) := (squareGrid.induce (raster K)).Reachable (toVertex ⟨x, hx⟩) (toVertex z)
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro z
    filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 by norm_num)] with w hw
    have h := sameComponent z w hw
    exact propext ⟨(·.trans h.symm), (·.trans h)⟩
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have hxy : P ⟨y, hy⟩ := (hl.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hx⟩).symm ▸
    SimpleGraph.Reachable.refl _
  exact (pixel_reachable (S := raster K) (p := x) (fun _ hv => ⟨x, hx, hv⟩) hax).symm.trans
    (hxy.trans (pixel_reachable (S := raster K) (p := y) (fun _ hv => ⟨y, hy, hv⟩) hby))

lemma raster_finite {K : Set (ℝ × ℝ)} (hK : IsCompact K) : (raster K).Finite := by
  obtain ⟨lx, hlx⟩ := (hK.image continuous_fst).bddBelow
  obtain ⟨ly, hly⟩ := (hK.image continuous_snd).bddBelow
  obtain ⟨ux, hux⟩ := (hK.image continuous_fst).bddAbove
  obtain ⟨uy, huy⟩ := (hK.image continuous_snd).bddAbove
  apply (Set.finite_Icc (⌊lx⌋ - 1, ⌊ly⌋ - 1) (⌊ux⌋ + 1, ⌊uy⌋ + 1)).subset
  rintro v ⟨p, hp, hx, hy⟩
  have ax' : ⌊lx⌋ ≤ ⌊p.1⌋ := Int.floor_mono (hlx ⟨p, hp, rfl⟩)
  have ay' : ⌊ly⌋ ≤ ⌊p.2⌋ := Int.floor_mono (hly ⟨p, hp, rfl⟩)
  have bx' : ⌊p.1⌋ ≤ ⌊ux⌋ := Int.floor_mono (hux ⟨p, hp, rfl⟩)
  have by'' : ⌊p.2⌋ ≤ ⌊uy⌋ := Int.floor_mono (huy ⟨p, hp, rfl⟩)
  change |v.1 - ⌊p.1⌋| ≤ 1 at hx
  change |v.2 - ⌊p.2⌋| ≤ 1 at hy
  rw [abs_le] at hx hy
  exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩

noncomputable def scale (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / h, p.2 / h)

lemma scale_continuous (h : ℝ) : Continuous (scale h) :=
  (continuous_fst.div_const h).prodMk (continuous_snd.div_const h)

def rasterAt (h : ℝ) (K : Set (ℝ × ℝ)) := raster (scale h '' K)

private lemma pixel_error {z : ℤ} {p h : ℝ} (hh : 0 < h) (hz : |z - ⌊p / h⌋| ≤ 1) :
    |h * z - p| < 2 * h := by
  have h₁ := Int.floor_le (p / h)
  have h₂ := Int.lt_floor_add_one (p / h)
  obtain ⟨hx, hy⟩ := abs_le.mp hz
  have hx' : (-1 : ℝ) ≤ z - (⌊p / h⌋ : ℤ) := by exact_mod_cast hx
  have hy' : (z : ℝ) - (⌊p / h⌋ : ℤ) ≤ 1 := by exact_mod_cast hy
  have h₃ := (le_div_iff₀ hh).mp h₁
  have h₄ := (div_lt_iff₀ hh).mp h₂
  rw [abs_lt]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hx' hh.le,
    mul_le_mul_of_nonneg_right hy' hh.le]

lemma rasterAt_thickening {z : ℤ × ℤ} {h : ℝ} {K : Set (ℝ × ℝ)}
    (hh : 0 < h) (hz : z ∈ rasterAt h K) :
    (h * z.1, h * z.2) ∈ Metric.thickening (2 * h) K := by
  obtain ⟨_, ⟨p, hp, rfl⟩, hx, hy⟩ := hz
  apply Metric.mem_thickening_iff.mpr
  refine ⟨p, hp, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨pixel_error hh hx, pixel_error hh hy⟩

lemma eventually_rasterAt_disjoint_iff {K L : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hL : IsCompact L) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Disjoint (rasterAt h K) (rasterAt h L) ↔ Disjoint K L := by
  by_cases hd : Disjoint K L
  · obtain ⟨r, hr, hsep⟩ := hd.exists_thickenings hK hL.isClosed
    have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < r / 2 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hhr
    refine ⟨fun _ => hd, fun _ => Set.disjoint_left.mpr ?_⟩
    intro z hz hw
    have hlt : 2 * h ≤ r := by linarith
    exact Set.disjoint_left.mp hsep
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hz))
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hw))
  · filter_upwards with h
    refine ⟨fun hgrid => ?_, fun hdis => (hd hdis).elim⟩
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp hgrid
      (show snap (scale h p) ∈ rasterAt h K from ⟨_, ⟨p, hp, rfl⟩, snap_mem _⟩)
      (show snap (scale h p) ∈ rasterAt h L from ⟨_, ⟨p, hq, rfl⟩, snap_mem _⟩)

theorem finite_grid_realization {ι : Type*} [Finite ι] (K : ι → Set (ℝ × ℝ))
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ i, (rasterAt h (K i)).Finite ∧ (squareGrid.induce (rasterAt h (K i))).Preconnected) ∧
      (∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j)) := by
  have pairs : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j) := by
    exact Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      eventually_rasterAt_disjoint_iff (hc i) (hc j)
  filter_upwards [pairs] with h hh
  exact ⟨fun i => ⟨raster_finite ((hc i).image (scale_continuous h)),
    raster_preconnected ((hp i).image _ (scale_continuous h).continuousOn)⟩, hh⟩

def coords (p : ℝ²) : ℝ × ℝ := (p 0, p 1)

lemma coords_injective : Function.Injective coords := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma coords_continuous : Continuous coords :=
  (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)

theorem plane_grid_realization {ι : Type*} [Finite ι] (K : ι → Set ℝ²)
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∃ A : ι → Set (ℤ × ℤ),
      (∀ i, (A i).Finite ∧ (squareGrid.induce (A i)).Preconnected) ∧
      (∀ i j, Disjoint (A i) (A j) ↔ Disjoint (K i) (K j)) := by
  obtain ⟨h, h₁, h₂⟩ := (finite_grid_realization (fun i => coords '' K i)
    (fun i => (hc i).image coords_continuous)
    (fun i => (hp i).image _ coords_continuous.continuousOn)).exists
  exact ⟨_, h₁, fun i j => (h₂ i j).trans (Set.disjoint_image_iff coords_injective)⟩

section Potentials

variable {W V E J F : Type*}

noncomputable def atom (w : W) (u : W) : ℚ := by classical exact if w = u then 1 else 0

noncomputable def push [Fintype W] (f : W → V) : (W → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun z := ∑ w, z w • atom (f w)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a z := by simp [Finset.smul_sum, mul_smul]

lemma push_atom [Fintype W] (f : W → V) (w : W) : push f (atom w) = atom (f w) := by
  classical
  change (∑ u, (if w = u then (1 : ℚ) else 0) • atom (f u)) = _
  simp [ite_smul]

lemma push_comp [Fintype W] [Fintype V] {U : Type*} (f : W → V) (g : V → U)
    (z : W → ℚ) : push g (push f z) = push (g ∘ f) z := by
  change push g (∑ w, z w • atom (f w)) = _
  simp only [map_sum, map_smul, push_atom]
  rfl

lemma push_id [Fintype W] (z : W → ℚ) : push id z = z := by
  classical
  ext w
  simp [push, atom]

noncomputable def net [Fintype E] (s t : E → V) : (E → ℚ) →ₗ[ℚ] (V → ℚ) :=
  push t - push s

lemma net_atom [Fintype E] (s t : E → V) (e : E) : net s t (atom e) = atom (t e) - atom (s e) := by
  simp [net, push_atom]

lemma net_push [Fintype W] [Fintype E] (s t : E → W) (π : W → V) (z : E → ℚ) :
    push π (net s t z) = net (π ∘ s) (π ∘ t) z := by simp [net, map_sub, push_comp]

lemma net_sum [Fintype E] [Fintype J] (s t : E ⊕ J → W) (z : E → ℚ) (w : J → ℚ) :
    net s t (Sum.elim z w) =
      net (s ∘ Sum.inl) (t ∘ Sum.inl) z + net (s ∘ Sum.inr) (t ∘ Sum.inr) w := by
  simp [net, push, Fintype.sum_sum_type]
  abel

def ExactDual [Fintype E] (s t : E → V) (l r : E → F) : Prop :=
  ∀ z : E → ℚ, net s t z = 0 ↔ ∃ c : F → ℚ, ∀ e, z e = c (l e) - c (r e)

lemma atom_sub_mem_range_of_joined [Fintype J] (s t : J → W) {a b : W}
    (h : Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) a b) :
    atom b - atom a ∈ LinearMap.range (net s t) := by
  induction h with
  | rel a b h =>
    obtain ⟨j, rfl, rfl⟩ := h
    exact ⟨atom j, net_atom s t j⟩
  | refl a => simp
  | symm a b _ ih => simpa using (LinearMap.range (net s t)).neg_mem ih
  | trans a b c _ _ ih₁ ih₂ =>
    convert (LinearMap.range (net s t)).add_mem ih₂ ih₁ using 1
    abel

lemma mem_internal_range [Fintype J] [Fintype W] [Fintype V] (s t : J → W)
    (π : W → V) (anchor : V → W)
    (joined : ∀ w, Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) (anchor (π w)) w)
    {b : W → ℚ} (hb : push π b = 0) :
    b ∈ LinearMap.range (net s t) := by
  have h₁ : (∑ w, b w • (atom w - atom (anchor (π w)))) ∈ LinearMap.range (net s t) :=
    Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (atom_sub_mem_range_of_joined s t (joined w))
  have h₂ : push (anchor ∘ π) b = 0 := by rw [← push_comp, hb, map_zero]
  simp only [smul_sub, Finset.sum_sub_distrib] at h₁
  change push id b - push (anchor ∘ π) b ∈ _ at h₁
  simpa [push_id, h₂] using h₁

theorem exactDual_contract [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (s t : E ⊕ J → W) (l r : E ⊕ J → F) (hD : ExactDual s t l r)
    (π : W → V) (anchor : V → W) (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w) :
    ExactDual (π ∘ s ∘ Sum.inl) (π ∘ t ∘ Sum.inl) (l ∘ Sum.inl) (r ∘ Sum.inl) := by
  have collapsed (w : J → ℚ) : push π (net (s ∘ Sum.inr) (t ∘ Sum.inr) w) = 0 := by
    rw [net_push]
    have heq : π ∘ s ∘ Sum.inr = π ∘ t ∘ Sum.inr := funext internal
    simp [heq, net]
  intro z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := mem_internal_range (s ∘ Sum.inr) (t ∘ Sum.inr) π anchor joined
      (b := -net (s ∘ Sum.inl) (t ∘ Sum.inl) z) (by rw [map_neg, net_push, hz, neg_zero])
    have hfull : net s t (Sum.elim z w) = 0 := by rw [net_sum, hw, add_neg_cancel]
    obtain ⟨c, hc⟩ := (hD _).mp hfull
    exact ⟨c, fun e => hc (.inl e)⟩
  · rintro ⟨c, hc⟩
    let w (j : J) := c (l (.inr j)) - c (r (.inr j))
    have hfull : net s t (Sum.elim z w) = 0 :=
      (hD _).mpr ⟨c, fun e => by cases e with | inl e => exact hc e | inr j => rfl⟩
    have hh := congrArg (push π) hfull
    simpa only [net_sum, map_add, collapsed, add_zero, net_push, map_zero] using hh

abbrev GridPoint := ℤ × ℤ
abbrev GridEdge := GridPoint ⊕ GridPoint

def gridHead : GridEdge → GridPoint := Sum.elim id id
def gridTail : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1 - 1, p.2)) (fun p => (p.1, p.2 - 1))
def faceLeft : GridEdge → GridPoint :=
  Sum.elim id (fun p => (p.1 + 1, p.2))
def faceRight : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1, p.2 + 1)) id

def primitive (f : ℤ → ℚ) (x : ℤ) : ℚ :=
  x.inductionOn' 0 0 (fun i _ a => a + f i) (fun i _ a => a - f (i - 1))

lemma primitive_zero (f : ℤ → ℚ) : primitive f 0 = 0 := Int.inductionOn'_self

lemma primitive_succ (f : ℤ → ℚ) (x : ℤ) : primitive f (x + 1) = primitive f x + f x := by
  by_cases hx : 0 ≤ x
  · exact Int.inductionOn'_add_one hx
  · have he : primitive f (x + 1 - 1) = primitive f (x + 1) - f (x + 1 - 1) :=
      Int.inductionOn'_sub_one (by omega : x + 1 ≤ (0 : ℤ))
    simp only [add_sub_cancel_right] at he
    linarith

lemma grid_integral (H V : ℤ → ℤ → ℚ)
    (hdiv : ∀ i j, H (i + 1) j + V i (j + 1) = H i j + V i j) :
    ∃ c : GridPoint → ℚ, (∀ i j, H i j = c (i, j) - c (i, j + 1)) ∧
      (∀ i j, V i j = c (i + 1, j) - c (i, j)) := by
  let c (p : GridPoint) := primitive (fun i => V i p.2) p.1 - primitive (H 0) p.2
  have hv (i j : ℤ) : c (i + 1, j) = c (i, j) + V i j := by simp [c, primitive_succ]; ring
  refine ⟨c, ?_, fun i j => by rw [hv]; ring⟩
  intro i j
  have step (i : ℤ) :
      (H i j = c (i, j) - c (i, j + 1)) ↔ (H (i + 1) j = c (i + 1, j) - c (i + 1, j + 1)) := by
    rw [hv, hv]
    constructor <;> intro hh <;> linarith [hdiv i j]
  refine Int.inductionOn' i 0 ?_ (fun n _ => (step n).mp) ?_
  · simp [c, primitive_zero, primitive_succ]
  · intro n _ ih
    apply (step (n - 1)).mpr
    simpa using ih

lemma push_inj_apply [Fintype E] (f : E → W) (hf : Function.Injective f) (z : E → ℚ) (e : E) :
    push f z (f e) = z e := by
  classical
  simp [push, atom, hf.eq_iff, mul_ite]

lemma push_outside [Fintype E] (f : E → W) (z : E → ℚ) (w : W) (hw : w ∉ Set.range f) :
    push f z w = 0 := by
  classical
  have hn : ∀ e, f e ≠ w := fun e he => hw ⟨e, he⟩
  simp [push, atom, hn]

private lemma head_atom (e : GridEdge) (i j : ℤ) :
    atom (gridHead e) (i, j) = atom e (.inl (i, j)) + atom e (.inr (i, j)) := by
  classical
  cases e with
  | inl p => by_cases h : p = (i, j) <;> simp [gridHead, atom, h]
  | inr p => by_cases h : p = (i, j) <;> simp [gridHead, atom, h]

private lemma tail_atom (e : GridEdge) (i j : ℤ) :
    atom (gridTail e) (i, j) = atom e (.inl (i + 1, j)) + atom e (.inr (i, j + 1)) := by
  classical
  rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> simp [gridTail, atom, Prod.mk.injEq, sub_eq_iff_eq_add]

lemma grid_net_apply [Fintype E] (key : E → GridEdge) (z : E → ℚ) (i j : ℤ) :
    net (gridTail ∘ key) (gridHead ∘ key) z (i, j) =
      (push key z (.inl (i, j)) + push key z (.inr (i, j))) -
      (push key z (.inl (i + 1, j)) + push key z (.inr (i, j + 1))) := by
  classical
  simp [net, push, head_atom, tail_atom, mul_add, Finset.sum_add_distrib]

def missing (key : E → GridEdge) (a b : GridPoint) : Prop :=
  ∃ d ∉ Set.range key, faceLeft d = a ∧ faceRight d = b

theorem grid_exactDual [Fintype E] (key : E → GridEdge) (inj : Function.Injective key) :
    ExactDual (gridTail ∘ key) (gridHead ∘ key)
      (Quot.mk (missing key) ∘ faceLeft ∘ key) (Quot.mk (missing key) ∘ faceRight ∘ key) := by
  classical
  intro z
  let H (i j : ℤ) := push key z (.inl (i, j))
  let V (i j : ℤ) := push key z (.inr (i, j))
  have diviff : net (gridTail ∘ key) (gridHead ∘ key) z = 0 ↔
      ∀ i j, H (i + 1) j + V i (j + 1) = H i j + V i j := by
    constructor
    · intro hz i j
      have he := congrFun hz (i, j)
      rw [grid_net_apply] at he
      exact (sub_eq_zero.mp he).symm
    · intro he
      funext ⟨i, j⟩
      exact (grid_net_apply key z i j).trans (sub_eq_zero.mpr (he i j).symm)
  rw [diviff]
  constructor
  · intro hdiv
    obtain ⟨c, hH, hV⟩ := grid_integral H V hdiv
    have hgrad (e : GridEdge) : push key z e = c (faceLeft e) - c (faceRight e) := by
      rcases e with ⟨i, j⟩ | ⟨i, j⟩
      · exact hH i j
      · exact hV i j
    have compat : ∀ a b, missing key a b → c a = c b := by
      rintro _ _ ⟨e, he, rfl, rfl⟩
      exact sub_eq_zero.mp ((hgrad e).symm.trans (push_outside key z e he))
    exact ⟨Quot.lift c compat, fun e => (push_inj_apply key inj z e).symm.trans (hgrad (key e))⟩
  · rintro ⟨c, hc⟩
    let q := Quot.mk (missing key)
    have he (d : GridEdge) : push key z d = c (q (faceLeft d)) - c (q (faceRight d)) := by
      by_cases hd : d ∈ Set.range key
      · obtain ⟨e, rfl⟩ := hd
        exact (push_inj_apply key inj z e).trans (hc e)
      · have hq : q (faceLeft d) = q (faceRight d) := Quot.sound ⟨d, hd, rfl, rfl⟩
        simp [hq, push_outside key z d hd]
    intro i j
    dsimp only [H, V]
    rw [he, he, he, he]
    simp [faceLeft, faceRight]

end Potentials

section LinearAlgebraEuler

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable {k : Type*} [Field k]

omit [Fintype V] in
lemma circulation_support_card [DecidableEq k] (edge : E → Finset V)
    (two : ∀ e, (edge e).card = 2) (simple : Function.Injective edge)
    (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    {z : E → k} (hne : z ≠ 0) (hcycle : M.mulVec z = 0) :
    3 ≤ (Finset.univ.filter fun e => z e ≠ 0).card := by
  classical
  let S := Finset.univ.filter fun e => z e ≠ 0
  have hs {e : E} : e ∈ S ↔ z e ≠ 0 := by simp [S]
  have another {e : E} (he : e ∈ S) {v : V} (hv : v ∈ edge e) :
      ∃ f ∈ S.erase e, v ∈ edge f := by
    by_contra! no
    have eq : (M.mulVec z) v = M v e * z e := by
      apply Finset.sum_eq_single e
      · intro f _ hfe
        by_cases hf : f ∈ S
        · have hvf := no f (Finset.mem_erase.mpr ⟨hfe, hf⟩)
          have hM : M v f = 0 := not_ne_iff.mp (fun hp => hvf ((suppM v f).mp hp))
          simp [hM]
        · have hz : z f = 0 := by simpa [S] using hf
          simp [hz]
      · simp
    have hzero : (M.mulVec z) v = 0 := congrFun hcycle v
    exact (mul_ne_zero ((suppM v e).mpr hv) (hs.mp he)) (eq.symm.trans hzero)
  by_contra! hcard
  have hz : ∃ e, z e ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨e, he⟩ := hz
  have hem := hs.mpr he
  have hone : (S.erase e).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hem]
    change S.card < 3 at hcard
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [two]; decide : 0 < (edge e).card)
  obtain ⟨f, hf, _⟩ := another hem hv
  have sub : edge e ⊆ edge f := by
    intro w hw
    obtain ⟨g, hg, hwg⟩ := another hem hw
    exact (Finset.card_le_one.mp hone g hg f hf) ▸ hwg
  have heq : e = f := simple (Finset.eq_of_subset_of_card_le sub (by rw [two, two]))
  exact (Finset.mem_erase.mp hf).1 heq.symm

omit [Fintype V] in
lemma circulation_support_card_ge_four [DecidableEq V] [DecidableEq k] (edge : E → Finset V)
    (two : ∀ e, (edge e).card = 2) (simple : Function.Injective edge)
    (no_tri : ¬ ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (∃ e₁, edge e₁ = {a, b}) ∧ (∃ e₂, edge e₂ = {b, c}) ∧ (∃ e₃, edge e₃ = {a, c}))
    (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    {z : E → k} (hne : z ≠ 0) (hcycle : M.mulVec z = 0) :
    4 ≤ (Finset.univ.filter fun e => z e ≠ 0).card := by
  classical
  let S := Finset.univ.filter fun e => z e ≠ 0
  have hs {e : E} : e ∈ S ↔ z e ≠ 0 := by simp [S]
  have another {e : E} (he : e ∈ S) {v : V} (hv : v ∈ edge e) :
      ∃ f ∈ S.erase e, v ∈ edge f := by
    by_contra! no
    have eq : (M.mulVec z) v = M v e * z e := by
      apply Finset.sum_eq_single e
      · intro f _ hfe
        by_cases hf : f ∈ S
        · have hvf := no f (Finset.mem_erase.mpr ⟨hfe, hf⟩)
          have hM : M v f = 0 := not_ne_iff.mp (fun hp => hvf ((suppM v f).mp hp))
          simp [hM]
        · have hz : z f = 0 := by simpa [S] using hf
          simp [hz]
      · simp
    have hzero : (M.mulVec z) v = 0 := congrFun hcycle v
    exact (mul_ne_zero ((suppM v e).mpr hv) (hs.mp he)) (eq.symm.trans hzero)
  have hge3 : 3 ≤ S.card := circulation_support_card edge two simple M suppM hne hcycle
  by_contra! hlt4
  have hcard3 : S.card = 3 := by change S.card < 4 at hlt4; omega
  obtain ⟨e₁, e₂, e₃, he₁₂, he₁₃, he₂₃, hS⟩ := Finset.card_eq_three.mp hcard3
  obtain ⟨a, b, hab, he₁⟩ := Finset.card_eq_two.mp (two e₁)
  have tri_step : ∀ (f g : E), e₁ ≠ f → e₁ ≠ g → f ≠ g → S = {e₁, f, g} → a ∈ edge f → False := by
    intro f g h₁f h₁g hfg hSfg haf
    have hc_ex : ∃ c : V, a ≠ c ∧ edge f = {a, c} := by
      obtain ⟨x, y, hxy, hfxy⟩ := Finset.card_eq_two.mp (two f)
      have hmem : a = x ∨ a = y := by simpa [hfxy] using haf
      rcases hmem with rfl | rfl
      · exact ⟨y, hxy, hfxy⟩
      · exact ⟨x, hxy.symm, hfxy.trans (Finset.pair_comm x a)⟩
    obtain ⟨c, hac, hf⟩ := hc_ex
    have hbc : b ≠ c := by
      rintro rfl
      exact h₁f.symm (simple (hf.trans he₁.symm))
    have hfS : f ∈ S := by simp [hSfg]
    have hcf : c ∈ edge f := by simp [hf]
    obtain ⟨h, hh, hch⟩ := another hfS hcf
    have hh_ne : h ≠ f := (Finset.mem_erase.mp hh).1
    have hh_mem : h = e₁ ∨ h = f ∨ h = g := by simpa [hSfg] using (Finset.mem_erase.mp hh).2
    have hcg : c ∈ edge g := by
      rcases hh_mem with rfl | rfl | rfl
      · have hcab : c = a ∨ c = b := by simpa [he₁] using hch
        rcases hcab with rfl | rfl
        · exact (hac rfl).elim
        · exact (hbc rfl).elim
      · exact (hh_ne rfl).elim
      · exact hch
    have he₁S : e₁ ∈ S := by simp [hSfg]
    have hbe₁ : b ∈ edge e₁ := by simp [he₁]
    obtain ⟨h', hh', hbh'⟩ := another he₁S hbe₁
    have hh'_ne : h' ≠ e₁ := (Finset.mem_erase.mp hh').1
    have hh'_mem : h' = e₁ ∨ h' = f ∨ h' = g := by simpa [hSfg] using (Finset.mem_erase.mp hh').2
    have hbg : b ∈ edge g := by
      rcases hh'_mem with rfl | rfl | rfl
      · exact (hh'_ne rfl).elim
      · have hbac : b = a ∨ b = c := by simpa [hf] using hbh'
        rcases hbac with rfl | rfl
        · exact (hab rfl).elim
        · exact (hbc rfl).elim
      · exact hbh'
    have hsub : ({b, c} : Finset V) ⊆ edge g := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hbg
      · exact (Finset.mem_singleton.mp hu') ▸ hcg
    have hg : edge g = {b, c} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [two g, Finset.card_pair hbc])).symm
    exact no_tri ⟨a, b, c, hab, hbc, hac, ⟨e₁, he₁⟩, ⟨g, hg⟩, ⟨f, hf⟩⟩
  have he₁S : e₁ ∈ S := by simp [hS]
  have hae₁ : a ∈ edge e₁ := by simp [he₁]
  obtain ⟨f, hf, haf⟩ := another he₁S hae₁
  have hf_ne : f ≠ e₁ := (Finset.mem_erase.mp hf).1
  have hf_mem : f = e₁ ∨ f = e₂ ∨ f = e₃ := by simpa [hS] using (Finset.mem_erase.mp hf).2
  rcases hf_mem with h1 | h2 | h3
  · exact hf_ne h1
  · rw [h2] at haf
    exact tri_step e₂ e₃ he₁₂ he₁₃ he₂₃ hS haf
  · rw [h3] at haf
    have hS' : S = {e₁, e₃, e₂} := by
      rw [hS]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact tri_step e₃ e₂ he₁₃ he₁₂ he₂₃.symm hS' haf

noncomputable def faceBoundary (l r : E → F) (f : F) (e : E) : k := by
  classical exact (if l e = f then 1 else 0) - (if r e = f then 1 else 0)

theorem triangleFree_euler_of_face_potentials [DecidableEq V] [DecidableEq k]
    (hV : 3 ≤ Fintype.card V)
    (edge : E → Finset V) (two : ∀ e, (edge e).card = 2) (simple : Function.Injective edge)
    (no_tri : ¬ ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (∃ e₁, edge e₁ = {a, b}) ∧ (∃ e₂, edge e₂ = {b, c}) ∧ (∃ e₃, edge e₃ = {a, c}))
    (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    (hcol : ∀ e, ∑ v : V, M v e = 0)
    (l r : E → F) (hface : ∀ f, M.mulVec (faceBoundary l r f) = 0)
    (hfill : ∀ z : E → k, M.mulVec z = 0 → ∃ c : F → k, ∀ e, z e = c (l e) - c (r e)) :
    2 * Fintype.card E ≤ 4 * Fintype.card V - 8 := by
  classical
  let B := faceBoundary (k := k) l r
  let A : Finset F := Finset.univ.filter fun f => B f ≠ 0
  have doubleCount : A.card • (4 : ℕ) ≤ (Finset.univ : Finset E).card • 2 := by
    apply Finset.card_nsmul_le_card_nsmul (fun f e => B f e ≠ 0)
    · intro f hf
      exact circulation_support_card_ge_four edge two simple no_tri M suppM
        (Finset.mem_filter.mp hf).2 (hface f)
    · intro e _
      apply le_trans (Finset.card_le_card (t := {l e, r e}) ?_) Finset.card_le_two
      intro f hf
      by_contra! hn
      have hz := (Finset.mem_filter.mp hf).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact hz (by simp [B, faceBoundary, Ne.symm hn.1, Ne.symm hn.2])
  let σ : (V → k) →ₗ[k] k :=
    { toFun := fun y => ∑ v : V, y v
      map_add' := fun x y => Finset.sum_add_distrib
      map_smul' := fun c x => by simp [Finset.mul_sum] }
  have hrange_le : LinearMap.range M.mulVecLin ≤ LinearMap.ker σ := by
    rintro y ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ v : V, (M.mulVec z) v = 0
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    have h0 : ∀ e : E, ∑ v : V, M v e * z e = 0 := fun e => by
      rw [← Finset.sum_mul, hcol e, zero_mul]
    simp [h0]
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hσ_top : LinearMap.range σ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨fun v => if v = v₀ then c else 0, ?_⟩
    change ∑ v : V, (if v = v₀ then c else 0) = c
    simp
  have hσ_rn := σ.finrank_range_add_finrank_ker
  rw [hσ_top, finrank_top, Module.finrank_self, Module.finrank_pi] at hσ_rn
  have hrange_bd : Module.finrank k (LinearMap.range M.mulVecLin) + 1 ≤ Fintype.card V := by
    have hmono := Submodule.finrank_mono hrange_le
    omega
  have htotal := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at htotal
  have hB_sum_univ : ∑ f : F, B f = 0 := by
    ext e
    simp only [Finset.sum_apply, Pi.zero_apply, B, faceBoundary, Finset.sum_sub_distrib]
    simp
  have hB_sum_A : ∑ f ∈ A, B f = 0 := by
    rw [← hB_sum_univ]
    apply Finset.sum_subset (Finset.subset_univ A)
    intro f _ hfA
    simpa [A] using hfA
  by_cases hAne : A.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hAne
    let A' : Finset F := A.erase f₀
    have hA'card : A'.card + 1 = A.card := Finset.card_erase_add_one hf₀
    have hBf₀ : B f₀ = - ∑ f ∈ A', B f := by
      have hsplit := Finset.add_sum_erase A B hf₀
      rw [hB_sum_A] at hsplit
      exact eq_neg_of_add_eq_zero_left hsplit
    let column' (f : A') : E → k := B f.val
    have hmem_span : ∀ f ∈ A, B f ∈ Submodule.span k (Set.range column') := by
      intro f hf
      by_cases hff₀ : f = f₀
      · rw [hff₀, hBf₀]
        apply Submodule.neg_mem
        apply Submodule.sum_mem
        intro g hg
        exact Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨f, Finset.mem_erase.mpr ⟨hff₀, hf⟩⟩, rfl⟩
    have hspan' : LinearMap.ker M.mulVecLin ≤ Submodule.span k (Set.range column') := by
      intro z hz
      obtain ⟨c, hc⟩ := hfill z hz
      have hcomb : z = ∑ f : F, c f • B f := by
        ext e; rw [hc]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, faceBoundary,
          mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
        simp
      rw [hcomb]
      apply Submodule.sum_mem
      intro f _
      by_cases hf : f ∈ A
      · exact Submodule.smul_mem _ _ (hmem_span f hf)
      · have hzero : B f = 0 := by simpa [A] using hf
        simp [hzero]
    have hker : Module.finrank k (LinearMap.ker M.mulVecLin) ≤ A'.card := by
      simpa only [Fintype.card_coe] using
        (Submodule.finrank_mono hspan').trans (finrank_range_le_card column')
    have hcount : A.card * 4 ≤ Fintype.card E * 2 := by simpa using doubleCount
    omega
  · have hker_bot : LinearMap.ker M.mulVecLin ≤ ⊥ := by
      intro z hz
      obtain ⟨c, hc⟩ := hfill z hz
      have hcomb : z = ∑ f : F, c f • B f := by
        ext e; rw [hc]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, faceBoundary,
          mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
        simp
      rw [Submodule.mem_bot, hcomb]
      apply Finset.sum_eq_zero
      intro f _
      have hfA : f ∉ A := fun hm => hAne ⟨f, hm⟩
      have hzero : B f = 0 := by simpa [A] using hfA
      simp [hzero]
    have hker0 : Module.finrank k (LinearMap.ker M.mulVecLin) = 0 := by
      have := Submodule.finrank_mono hker_bot
      rw [finrank_bot] at this
      omega
    omega

end LinearAlgebraEuler

section GridMinorBound

variable {W V E J F : Type*}

lemma exactDual_triangleFree_bound [DecidableEq V] [Fintype V] [Fintype E]
    (hV : 3 ≤ Fintype.card V) (s t : E → V)
    (different : ∀ e, s e ≠ t e)
    (simple : Function.Injective (fun e => ({s e, t e} : Finset V)))
    (no_tri : ¬ ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (∃ e₁, ({s e₁, t e₁} : Finset V) = {a, b}) ∧
      (∃ e₂, ({s e₂, t e₂} : Finset V) = {b, c}) ∧
      (∃ e₃, ({s e₃, t e₃} : Finset V) = {a, c}))
    (l r : E → F) (hD : ExactDual s t l r) :
    2 * Fintype.card E ≤ 4 * Fintype.card V - 8 := by
  classical
  let D := Finset.univ.image l ∪ Finset.univ.image r
  let L (e : E) : D := ⟨l e, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let R (e : E) : D := ⟨r e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let M (v : V) (e : E) := atom (t e) v - atom (s e) v
  have eq (z : E → ℚ) : Matrix.mulVec M z = net s t z := by
    ext v
    simp [Matrix.mulVec, dotProduct, M, net, push, mul_comm, mul_sub, Finset.sum_sub_distrib]
  apply triangleFree_euler_of_face_potentials hV (fun e => ({s e, t e} : Finset V))
    (fun e => by simp [different e]) simple no_tri M _ _ L R
  · intro f
    rw [eq]
    apply (hD _).mpr
    refine ⟨fun p => atom p f.val, fun e => ?_⟩
    simp only [faceBoundary, atom]
    have h₁ : (L e = f) ↔ l e = f.val := Subtype.ext_iff
    have h₂ : (R e = f) ↔ r e = f.val := Subtype.ext_iff
    simp [h₁, h₂]
  · intro z hz
    obtain ⟨c, hc⟩ := (hD _).mp ((eq z).symm.trans hz)
    exact ⟨fun p => c p.val, hc⟩
  · intro v e
    by_cases h : s e = v
    · subst v
      simp [M, atom, (different e).symm]
    · by_cases h' : t e = v
      · subst v
        simp [M, atom, h]
      · simp [M, atom, h, h', Ne.symm h, Ne.symm h']
  · intro e
    rw [Finset.sum_sub_distrib]
    have hsum_atom : ∀ w : V, ∑ v : V, atom w v = 1 := fun w => by
      rw [Finset.sum_eq_single w]
      · simp [atom]
      · intro v _ hvw
        simp [atom, Ne.symm hvw]
      · simp
    rw [hsum_atom, hsum_atom, sub_self]

lemma injective_net [Fintype E] [Fintype W] (s t : E → W) (p : W → V)
    (hp : Function.Injective p) (z : E → ℚ) :
    net (p ∘ s) (p ∘ t) z = 0 ↔ net s t z = 0 := by
  rw [← net_push]
  refine ⟨fun h => funext fun w => ?_, fun h => by simp [h]⟩
  exact (push_inj_apply p hp _ w).symm.trans (congrFun h (p w))

theorem euler_grid_minor [DecidableEq V] [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (hV : 3 ≤ Fintype.card V)
    (s t : E ⊕ J → W) (p : W → GridPoint) (hp : Function.Injective p)
    (key : E ⊕ J → GridEdge) (inj : Function.Injective key)
    (tail : gridTail ∘ key = p ∘ s) (head : gridHead ∘ key = p ∘ t)
    (π : W → V) (anchor : V → W)
    (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w)
    (different : ∀ e : E, π (s (.inl e)) ≠ π (t (.inl e)))
    (simple : Function.Injective (fun e : E => ({π (s (.inl e)), π (t (.inl e))} : Finset V)))
    (no_tri : ¬ ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (∃ e₁, ({π (s (.inl e₁)), π (t (.inl e₁))} : Finset V) = {a, b}) ∧
      (∃ e₂, ({π (s (.inl e₂)), π (t (.inl e₂))} : Finset V) = {b, c}) ∧
      (∃ e₃, ({π (s (.inl e₃)), π (t (.inl e₃))} : Finset V) = {a, c})) :
    2 * Fintype.card E ≤ 4 * Fintype.card V - 8 := by
  let l := Quot.mk (missing key) ∘ faceLeft ∘ key
  let r := Quot.mk (missing key) ∘ faceRight ∘ key
  have hD : ExactDual s t l r := by
    intro z
    have hD := grid_exactDual key inj z
    rw [tail, head, injective_net s t p hp] at hD
    exact hD
  exact exactDual_triangleFree_bound hV _ _ different simple no_tri _ _
    (exactDual_contract s t l r hD π anchor internal joined)

end GridMinorBound

section Connectors

variable {X V E : Type*}

lemma before_target (G : SimpleGraph X) {C T : Set X} {a b : C}
    (p : (G.induce C).Walk a b) (ha : a.val ∉ T) (hb : b.val ∈ T) :
    ∃ D : Set X, D ⊆ C ∧ a.val ∈ D ∧ Disjoint D T ∧ (G.induce D).Preconnected ∧
      ∃ x ∈ D, ∃ y ∈ T, G.Adj x y := by
  classical
  induction p with
  | nil => exact (ha hb).elim
  | @cons a u b au p ih =>
    by_cases hu : u.val ∈ T
    · refine ⟨{a.val}, Set.singleton_subset_iff.mpr a.property, rfl, ?_, ?_, a.val, rfl, u.val, hu, au⟩
      · simpa using ha
      · intro x y
        have he : x = y := Subtype.ext (x.property.trans y.property.symm)
        rw [he]
    · obtain ⟨D, hDC, huD, hd, hc, tail⟩ := ih hu hb
      let S : Set X := {a.val, u.val}
      have aS : a.val ∈ S := by simp [S]
      have uS : u.val ∈ S := by simp [S]
      refine ⟨S ∪ D, Set.union_subset ?_ hDC, Or.inl aS, disjoint_union_left.mpr ⟨?_, hd⟩, ?_, ?_⟩
      · intro x hx
        rcases hx with rfl | h
        · exact a.property
        · exact h ▸ u.property
      · intro I hS hT x hx
        rcases hS hx with he | he
        · exact ha (he ▸ hT hx)
        · exact hu (he ▸ hT hx)
      · exact (G.induce_union_connected (G.induce_pair_connected_of_adj au).preconnected hc
          ⟨u.val, uS, huD⟩).preconnected
      · obtain ⟨x, hx, y, hy, hxy⟩ := tail
        exact ⟨x, Or.inr hx, y, hy, hxy⟩

lemma patches_reach {G : SimpleGraph X} {A B : Set X} (h : A ⊆ B)
    {x y : A} (p : (G.induce A).Reachable x y) :
    (G.induce B).Reachable ⟨x.val, h x.property⟩ ⟨y.val, h y.property⟩ :=
  p.map (⟨Set.inclusion h, fun ha => ha⟩ : G.induce A →g G.induce B)

theorem shrink_connectors [Finite E] (G : SimpleGraph X) (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (B : V → Set X) (C : E → Set X)
    (Bfin : ∀ v, (B v).Finite) (Cfin : ∀ e, (C e).Finite)
    (Bne : ∀ v, (B v).Nonempty) (Bconn : ∀ v, (G.induce (B v)).Preconnected)
    (Cconn : ∀ e, (G.induce (C e)).Preconnected)
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    ∃ R : V → Set X, (∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (G.induce (R v)).Preconnected) ∧
      (∀ v w, v ≠ w → Disjoint (R v) (R w)) ∧
      ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), G.Adj x y := by
  classical
  have expandBranch (e : E) : ∃ D : Set X, D ⊆ C e ∧ (D ∩ B (s e)).Nonempty ∧
      Disjoint D (B (t e)) ∧ (G.induce D).Preconnected ∧ ∃ x ∈ D, ∃ y ∈ B (t e), G.Adj x y := by
    obtain ⟨x, hx, hxs⟩ := Set.not_disjoint_iff.mp ((touch e (s e)).mpr (Or.inl rfl))
    obtain ⟨y, hy, hyt⟩ := Set.not_disjoint_iff.mp ((touch e (t e)).mpr (Or.inr rfl))
    have hxt := Set.disjoint_left.mp (BB _ _ (hne e)) hxs
    obtain ⟨p⟩ := Cconn e ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨D, hDC, hxD, hdt, hD, htouch⟩ := before_target G p hxt hyt
    exact ⟨D, hDC, ⟨x, hxD, hxs⟩, hdt, hD, htouch⟩
  choose D sub inter avoid conn bridge using expandBranch
  let R (v : V) := B v ∪ ⋃ e : {e // s e = v}, D e.val
  have Bsub (v : V) : B v ⊆ R v := Set.subset_union_left
  have Dsub (e : E) : D e ⊆ R (s e) := fun x hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨e, rfl⟩, hx⟩)
  have avoid' (e : E) (v : V) (h : s e ≠ v) : Disjoint (D e) (B v) := by
    by_cases ht : t e = v
    · exact ht ▸ avoid e
    · apply Disjoint.mono_left (sub e)
      by_contra! hh
      exact ((touch e v).mp hh).elim h ht
  refine ⟨R, ?_, ?_, ?_⟩
  · intro v
    refine ⟨(Bfin v).union (Set.finite_iUnion fun e => (Cfin e.val).subset (sub e.val)),
      (Bne v).mono (Bsub v), ?_⟩
    obtain ⟨a, ha⟩ := Bne v
    have reaches (p : R v) : (G.induce (R v)).Reachable ⟨a, Bsub v ha⟩ p := by
      rcases p with ⟨p, hp | hp⟩
      · exact patches_reach (Bsub v) (Bconn v ⟨a, ha⟩ ⟨p, hp⟩)
      · obtain ⟨⟨e, rfl⟩, he⟩ := Set.mem_iUnion.mp hp
        obtain ⟨d, hd, hb⟩ := inter e
        exact (patches_reach (Bsub _) (Bconn _ ⟨a, ha⟩ ⟨d, hb⟩)).trans
          (patches_reach (Dsub e) (conn e ⟨d, hd⟩ ⟨p, he⟩))
    exact fun p q => (reaches p).symm.trans (reaches q)
  · intro v w hvw
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) (hy | hy)
    · exact Set.disjoint_left.mp (BB _ _ hvw) hx hy
    · obtain ⟨⟨e, he⟩, hy'⟩ := Set.mem_iUnion.mp hy
      exact Set.disjoint_left.mp (avoid' e v (he ▸ hvw.symm)) hy' hx
    · obtain ⟨⟨e, he⟩, hx'⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (avoid' e w (he ▸ hvw)) hx' hy
    · obtain ⟨⟨e, he⟩, hx'⟩ := Set.mem_iUnion.mp hx
      obtain ⟨⟨f, hf⟩, hy'⟩ := Set.mem_iUnion.mp hy
      have hef : e ≠ f := fun h => hvw (he.symm.trans ((congrArg s h).trans hf))
      exact Set.disjoint_left.mp (CC _ _ hef) (sub _ hx') (sub _ hy')
  · intro e
    obtain ⟨x, hx, y, hy, h⟩ := bridge e
    exact ⟨x, Dsub e hx, y, Bsub _ hy, h⟩

lemma grid_arrow {x y : GridPoint} (h : squareGrid.Adj x y) :
    (∃ d, gridTail d = x ∧ gridHead d = y) ∨ (∃ d, gridTail d = y ∧ gridHead d = x) := by
  obtain ⟨i, j⟩ := x
  obtain ⟨k, m⟩ := y
  rcases h with ⟨h, hd⟩ | ⟨h, hd⟩
  · change i = k at h
    subst k
    change |j - m| = 1 at hd
    rcases abs_choice (j - m) with hab | hab
    · exact Or.inr ⟨.inr (i, j), Prod.ext rfl (by dsimp [gridTail]; omega), rfl⟩
    · exact Or.inl ⟨.inr (i, m), Prod.ext rfl (by dsimp [gridTail]; omega), rfl⟩
  · change j = m at h
    subst m
    change |i - k| = 1 at hd
    rcases abs_choice (i - k) with hab | hab
    · exact Or.inr ⟨.inl (i, j), Prod.ext (by dsimp [gridTail]; omega) rfl, rfl⟩
    · exact Or.inl ⟨.inl (k, j), Prod.ext (by dsimp [gridTail]; omega) rfl, rfl⟩

theorem grid_branch_bound [DecidableEq V] [Fintype V] [Fintype E]
    (hV : 3 ≤ Fintype.card V) (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e, t e} : Finset V)))
    (no_tri : ¬ ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (∃ e₁, ({s e₁, t e₁} : Finset V) = {a, b}) ∧
      (∃ e₂, ({s e₂, t e₂} : Finset V) = {b, c}) ∧
      (∃ e₃, ({s e₃, t e₃} : Finset V) = {a, c}))
    (R : V → Set GridPoint)
    (Rprop : ∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (squareGrid.induce (R v)).Preconnected)
    (Rdis : ∀ v w, v ≠ w → Disjoint (R v) (R w))
    (bridge : ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), squareGrid.Adj x y) :
    2 * Fintype.card E ≤ 4 * Fintype.card V - 8 := by
  classical
  let (v : V) : Fintype (R v) := (Rprop v).1.fintype
  let W := (v : V) × R v
  let pos (w : W) : GridPoint := w.2.val
  have posinj : Function.Injective pos := by
    rintro ⟨v, x⟩ ⟨w, y⟩ he
    have hvw : v = w := by
      by_contra h
      exact Set.disjoint_left.mp (Rdis _ _ h) x.property ((show x.val = y.val from he) ▸ y.property)
    subst w
    exact congrArg (Sigma.mk v) (Subtype.ext he)
  have chooseBridge (e : E) : ∃ (a b : W) (d : GridEdge),
      (a.1 = s e ∧ b.1 = t e ∨ a.1 = t e ∧ b.1 = s e) ∧
      gridTail d = pos a ∧ gridHead d = pos b := by
    obtain ⟨x, hx, y, hy, hxy⟩ := bridge e
    rcases grid_arrow hxy with ⟨d, hd1, hd2⟩ | ⟨d, hd1, hd2⟩
    · exact ⟨⟨_, x, hx⟩, ⟨_, y, hy⟩, d, Or.inl ⟨rfl, rfl⟩, hd1, hd2⟩
    · exact ⟨⟨_, y, hy⟩, ⟨_, x, hx⟩, d, Or.inr ⟨rfl, rfl⟩, hd1, hd2⟩
  choose a b d owners tail head using chooseBridge
  have pairEq (e : E) : ({(a e).1, (b e).1} : Finset V) = {s e, t e} := by
    rcases owners e with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [ha, hb]
    · rw [ha, hb, Finset.pair_comm]
  have distinct (e : E) : (a e).1 ≠ (b e).1 := by
    rcases owners e with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simpa [ha, hb] using hne e
    · simpa [ha, hb] using (hne e).symm
  let J := {p : W × W // p.1.1 = p.2.1 ∧ ∃ k, gridTail k = pos p.1 ∧ gridHead k = pos p.2}
  have hJ (j : J) := j.property.2
  choose d' jt jh using hJ
  let src : E ⊕ J → W := Sum.elim a (fun j => j.val.1)
  let dst : E ⊕ J → W := Sum.elim b (fun j => j.val.2)
  let key : E ⊕ J → GridEdge := Sum.elim d d'
  have T (k : E ⊕ J) : gridTail (key k) = pos (src k) := by
    rcases k with e | j
    · exact tail e
    · exact jt j
  have H (k : E ⊕ J) : gridHead (key k) = pos (dst k) := by
    rcases k with e | j
    · exact head e
    · exact jh j
  have inj : Function.Injective key := by
    intro k k' he
    have hs := posinj ((T k).symm.trans ((congrArg gridTail he).trans (T k')))
    have ht := posinj ((H k).symm.trans ((congrArg gridHead he).trans (H k')))
    rcases k with e | j <;> rcases k' with f | i
    · apply congrArg Sum.inl
      apply simple
      exact (pairEq e).symm.trans ((congrArg₂ (fun x y : W => ({x.1, y.1} : Finset V)) hs ht).trans
        (pairEq f))
    · exfalso
      exact distinct e ((congrArg Sigma.fst hs).trans (i.property.1.trans (congrArg Sigma.fst ht).symm))
    · exfalso
      exact distinct f ((congrArg Sigma.fst hs).symm.trans (j.property.1.trans (congrArg Sigma.fst ht)))
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext hs ht))
  let anchor (v : V) : W := ⟨v, Classical.choose (Rprop v).2.1, Classical.choose_spec (Rprop v).2.1⟩
  let rel (x y : W) := ∃ j : J, src (.inr j) = x ∧ dst (.inr j) = y
  have step {v : V} {x y : R v} (adj : (squareGrid.induce (R v)).Adj x y) :
      Relation.EqvGen rel (⟨v, x⟩ : W) ⟨v, y⟩ := by
    rcases grid_arrow adj with h | h
    · exact .rel _ _ ⟨⟨(⟨v, x⟩, ⟨v, y⟩), rfl, h⟩, rfl, rfl⟩
    · exact .symm _ _ (.rel _ _ ⟨⟨(⟨v, y⟩, ⟨v, x⟩), rfl, h⟩, rfl, rfl⟩)
  have joins {v : V} {x y : R v} (p : (squareGrid.induce (R v)).Walk x y) :
      Relation.EqvGen rel (⟨v, x⟩ : W) ⟨v, y⟩ := by
    induction p with
    | nil => exact .refl _
    | cons adj _ ih => exact .trans _ _ _ (step adj) ih
  apply euler_grid_minor hV src dst pos posinj key inj (funext T) (funext H) Sigma.fst anchor
    (fun j => j.property.1) _ distinct
  · intro e f he
    exact simple ((pairEq e).symm.trans (he.trans (pairEq f)))
  · simpa only [Function.comp_apply, src, dst, Sum.elim_inl, pairEq] using no_tri
  · rintro ⟨v, w⟩
    obtain ⟨p⟩ := (Rprop v).2.2 (anchor v).2 w
    exact joins p

theorem grid_patch_bound [DecidableEq V] [Fintype V] [Fintype E]
    (hV : 3 ≤ Fintype.card V) (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e, t e} : Finset V)))
    (no_tri : ¬ ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (∃ e₁, ({s e₁, t e₁} : Finset V) = {a, b}) ∧
      (∃ e₂, ({s e₂, t e₂} : Finset V) = {b, c}) ∧
      (∃ e₃, ({s e₃, t e₃} : Finset V) = {a, c}))
    (B : V → Set ℝ²) (C : E → Set ℝ²)
    (Bprop : ∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v))
    (Cprop : ∀ e, IsCompact (C e) ∧ IsPreconnected (C e))
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    2 * Fintype.card E ≤ 4 * Fintype.card V - 8 := by
  let K : V ⊕ E → Set ℝ² := Sum.elim B C
  obtain ⟨A, info, dis⟩ := plane_grid_realization K
    (fun i => by cases i with | inl v => exact (Bprop v).2.1 | inr e => exact (Cprop e).1)
    (fun i => by cases i with | inl v => exact (Bprop v).2.2 | inr e => exact (Cprop e).2)
  have nonempty (v : V) : (A (.inl v)).Nonempty := by
    by_contra! hn
    have hD := (dis (.inl v) (.inl v)).mp (by simp [hn])
    exact (Bprop v).1.ne_empty (disjoint_self.mp hD)
  obtain ⟨R, hR, hdis, hbridge⟩ := shrink_connectors squareGrid s t hne (A ∘ Sum.inl) (A ∘ Sum.inr)
    (fun v => (info (.inl v)).1) (fun e => (info (.inr e)).1) nonempty
    (fun v => (info (.inl v)).2) (fun e => (info (.inr e)).2)
    (fun v w h => (dis _ _).mpr (BB v w h)) (fun e f h => (dis _ _).mpr (CC e f h))
    (fun e v => (not_congr (dis (.inr e) (.inl v))).trans (touch e v))
  exact grid_branch_bound hV s t hne simple no_tri R hR hdis hbridge

end Connectors

section SplitDrawing

private noncomputable def loCut : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
private noncomputable def hiCut : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩

private lemma cuts : (0 : unitInterval) < loCut ∧ loCut < hiCut ∧ hiCut < 1 := by
  change (0 : ℝ) < 1 / 3 ∧ (1 : ℝ) / 3 < 2 / 3 ∧ (2 : ℝ) / 3 < 1
  norm_num

private structure DrawArc (Q : Finset ℝ²) where
  src : Q
  dst : Q
  path : Path (src : ℝ²) (dst : ℝ²)
  inj : Function.Injective path
  vertex : ∀ (v : Q), (v : ℝ²) ∈ range path → v = src ∨ v = dst

private def DrawArc.tip {Q} (d : DrawArc Q) : Bool → Q
  | false => d.src
  | true => d.dst

private def outerTimes : Bool → Set unitInterval
  | false => Icc 0 loCut
  | true => Icc hiCut 1

private def DrawArc.outer {Q} (d : DrawArc Q) (b : Bool) : Set ℝ² :=
  d.path '' outerTimes b

private def DrawArc.middle {Q} (d : DrawArc Q) : Set ℝ² :=
  d.path '' Icc loCut hiCut

private lemma DrawArc.outer_props {Q} (d : DrawArc Q) (b : Bool) :
    (d.tip b : ℝ²) ∈ d.outer b ∧ IsCompact (d.outer b) ∧ IsPreconnected (d.outer b) := by
  cases b
  · exact ⟨⟨0, ⟨le_rfl, cuts.1.le⟩, d.path.source⟩, isCompact_Icc.image d.path.continuous,
      isPreconnected_Icc.image _ d.path.continuous.continuousOn⟩
  · exact ⟨⟨1, ⟨cuts.2.2.le, le_rfl⟩, d.path.target⟩, isCompact_Icc.image d.path.continuous,
      isPreconnected_Icc.image _ d.path.continuous.continuousOn⟩

private lemma DrawArc.outer_vertex {Q} (d : DrawArc Q) (b : Bool) (v : Q)
    (h : (v : ℝ²) ∈ d.outer b) : v = d.tip b := by
  obtain ⟨t, ht, hv⟩ := h
  rcases d.vertex v ⟨t, hv⟩ with hx | hy
  · cases b
    · exact hx
    · have he : t = 0 := d.inj (hv.trans ((congrArg Subtype.val hx).trans d.path.source.symm))
      have hle : hiCut ≤ 0 := he ▸ ht.1
      exact ((cuts.1.trans cuts.2.1).not_ge hle).elim
  · cases b
    · have he : t = 1 := d.inj (hv.trans ((congrArg Subtype.val hy).trans d.path.target.symm))
      have hle : 1 ≤ loCut := he ▸ ht.2
      exact ((cuts.2.1.trans cuts.2.2).not_ge hle).elim
    · exact hy

private lemma DrawArc.middle_avoids {Q} (d : DrawArc Q) (v : Q) :
    (v : ℝ²) ∉ d.middle := by
  rintro ⟨t, ht, hv⟩
  rcases d.vertex v ⟨t, hv⟩ with hx | hy
  · have he : t = 0 := d.inj (hv.trans ((congrArg Subtype.val hx).trans d.path.source.symm))
    exact cuts.1.not_ge (he ▸ ht.1)
  · have he : t = 1 := d.inj (hv.trans ((congrArg Subtype.val hy).trans d.path.target.symm))
    exact cuts.2.2.not_ge (he ▸ ht.2)

private lemma DrawArc.side_unique {Q} (d : DrawArc Q) {b c : Bool} {z : ℝ²}
    (hb : z ∈ d.outer b) (hc : z ∈ d.outer c) : b = c := by
  obtain ⟨t, ht, rfl⟩ := hb
  obtain ⟨u, hu, he⟩ := hc
  have := d.inj he
  subst u
  cases b <;> cases c
  · rfl
  · exact (cuts.2.1.not_ge (le_trans hu.1 ht.2)).elim
  · exact (cuts.2.1.not_ge (le_trans ht.1 hu.2)).elim
  · rfl

private lemma DrawArc.middle_meets {Q} (d : DrawArc Q) (b : Bool) :
    (d.middle ∩ d.outer b).Nonempty := by
  cases b
  · exact ⟨d.path loCut, ⟨loCut, ⟨le_rfl, cuts.2.1.le⟩, rfl⟩,
      ⟨loCut, ⟨cuts.1.le, le_rfl⟩, rfl⟩⟩
  · exact ⟨d.path hiCut, ⟨hiCut, ⟨cuts.2.1.le, le_rfl⟩, rfl⟩,
      ⟨hiCut, ⟨le_rfl, cuts.2.2.le⟩, rfl⟩⟩

theorem split_drawing {E : Type*} [Fintype E] (Q : Finset ℝ²)
    (edge : E → Finset Q) (curve : E → Set ℝ²)
    (hd : ∀ e : E, ∃ x y : Q, x ≠ y ∧ edge e = {x, y} ∧
      ∃ γ : Path (x : ℝ²) (y : ℝ²), Function.Injective γ ∧ curve e = range γ ∧
        ∀ v : Q, (v : ℝ²) ∈ curve e → v ∈ edge e)
    (hcross : ∀ e f : E, e ≠ f → curve e ∩ curve f ⊆
      Subtype.val '' ((edge e ∩ edge f : Finset Q) : Set Q)) :
    ∃ (B : Q → Set ℝ²) (C : E → Set ℝ²),
      (∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v)) ∧
      (∀ e, IsCompact (C e) ∧ IsPreconnected (C e)) ∧
      (∀ v w, v ≠ w → Disjoint (B v) (B w)) ∧
      (∀ e f, e ≠ f → Disjoint (C e) (C f)) ∧
      (∀ e v, ¬ Disjoint (C e) (B v) ↔ v ∈ edge e) := by
  classical
  have arcs (e : E) : ∃ d : DrawArc Q, edge e = {d.src, d.dst} ∧
      curve e = range d.path := by
    obtain ⟨x, y, _, hed, γ, hi, hγ, hv⟩ := hd e
    refine ⟨⟨x, y, γ, hi, fun v h => ?_⟩, hed, hγ⟩
    simpa only [hed, Finset.mem_insert, Finset.mem_singleton] using hv v (hγ ▸ h)
  choose d ends full using arcs
  have crossing {e f : E} (hef : e ≠ f) {z : ℝ²} (he : z ∈ range (d e).path)
      (hf : z ∈ range (d f).path) : ∃ v : Q, (v : ℝ²) = z := by
    have h := hcross e f hef ⟨(full e).symm ▸ he, (full f).symm ▸ hf⟩
    exact ⟨h.choose, h.choose_spec.2⟩
  let tips (v : Q) := {p : E × Bool // (d p.1).tip p.2 = v}
  let part (v : Q) : Option (tips v) → Set ℝ²
    | none => {(v : ℝ²)}
    | some p => (d p.val.1).outer p.val.2
  let B (v : Q) := ⋃ k, part v k
  have piece (v : Q) (k : Option (tips v)) :
      (v : ℝ²) ∈ part v k ∧ IsCompact (part v k) ∧ IsPreconnected (part v k) := by
    cases k with
    | none => exact ⟨mem_singleton _, isCompact_singleton, isPreconnected_singleton⟩
    | some p => simpa only [part, ← p.property] using (d p.val.1).outer_props p.val.2
  have memB {v : Q} {z : ℝ²} (h : z ∈ B v) :
      z = (v : ℝ²) ∨ ∃ e b, (d e).tip b = v ∧ z ∈ (d e).outer b := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp h
    cases k with
    | none => exact Or.inl hk
    | some p => exact Or.inr ⟨_, _, p.property, hk⟩
  have vertexB {v : Q} (x : Q) (h : (x : ℝ²) ∈ B v) : x = v := by
    rcases memB h with hx | ⟨e, b, ht, hx⟩
    · exact Subtype.ext hx
    · exact ((d e).outer_vertex b x hx).trans ht
  have wholeOuter {e : E} {b z} (h : z ∈ (d e).outer b) : z ∈ range (d e).path :=
    ⟨h.choose, h.choose_spec.2⟩
  have wholeMiddle {e : E} {z} (h : z ∈ (d e).middle) : z ∈ range (d e).path :=
    ⟨h.choose, h.choose_spec.2⟩
  refine ⟨B, fun e => (d e).middle, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact ⟨⟨_, mem_iUnion.mpr ⟨none, (piece v none).1⟩⟩,
      isCompact_iUnion (fun k => (piece v k).2.1),
      isPreconnected_iUnion ⟨_, mem_iInter.mpr (fun k => (piece v k).1)⟩
        (fun k => (piece v k).2.2)⟩
  · exact fun e => ⟨isCompact_Icc.image (d e).path.continuous,
      isPreconnected_Icc.image _ (d e).path.continuous.continuousOn⟩
  · intro v w hne
    apply disjoint_left.mpr
    intro z hv hw
    apply hne
    rcases memB hv with rfl | ⟨e, b, ht, he⟩
    · exact vertexB _ hw
    rcases memB hw with rfl | ⟨f, c, hu, hf⟩
    · exact (vertexB _ hv).symm
    by_cases h : e = f
    · subst f
      rw [← ht, ← hu, (d e).side_unique he hf]
    · obtain ⟨x, rfl⟩ := crossing h (wholeOuter he) (wholeOuter hf)
      exact (vertexB x hv).symm.trans (vertexB x hw)
  · intro e f hne
    apply disjoint_left.mpr
    intro z he hf
    obtain ⟨x, rfl⟩ := crossing hne (wholeMiddle he) (wholeMiddle hf)
    exact (d e).middle_avoids x he
  · intro e v
    constructor
    · intro hn
      obtain ⟨z, he, hv⟩ := not_disjoint_iff.mp hn
      rcases memB hv with rfl | ⟨f, b, ht, hf⟩
      · exact ((d e).middle_avoids _ he).elim
      by_cases h : e = f
      · subst f
        rw [ends, ← ht]
        cases b <;> simp [DrawArc.tip]
      · obtain ⟨x, rfl⟩ := crossing h (wholeMiddle he) (wholeOuter hf)
        exact ((d e).middle_avoids x he).elim
    · intro hv
      have side : ∃ b, (d e).tip b = v := by
        rw [ends, Finset.mem_insert, Finset.mem_singleton] at hv
        exact hv.elim (fun h => ⟨false, h.symm⟩) (fun h => ⟨true, h.symm⟩)
      obtain ⟨b, hb⟩ := side
      obtain ⟨z, hz, hleg⟩ := (d e).middle_meets b
      exact not_disjoint_iff.mpr ⟨z, hz, mem_iUnion.mpr ⟨some (⟨(e, b), hb⟩ : tips v), hleg⟩⟩

theorem straight_triangleFree_bound {E : Type*} [Fintype E] (Q : Finset ℝ²) (hQ : 3 ≤ Q.card)
    (edge : E → Finset Q) (curve : E → Set ℝ²)
    (hd : ∀ e : E, ∃ x y : Q, x ≠ y ∧ edge e = {x, y} ∧
      curve e = segment ℝ (x : ℝ²) (y : ℝ²) ∧
      ∀ v : Q, (v : ℝ²) ∈ curve e → v ∈ edge e)
    (inj : Function.Injective edge)
    (no_tri : ¬ ∃ a b c : Q, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (∃ e₁, edge e₁ = {a, b}) ∧ (∃ e₂, edge e₂ = {b, c}) ∧ (∃ e₃, edge e₃ = {a, c}))
    (cross : ∀ e f : E, e ≠ f → curve e ∩ curve f ⊆
      Subtype.val '' ((edge e ∩ edge f : Finset Q) : Set Q)) :
    2 * Fintype.card E ≤ 4 * Q.card - 8 := by
  classical
  have ep (e : E) : ∃ s t : Q, s ≠ t ∧ edge e = {s, t} := by
    obtain ⟨x, y, hne, hed, _⟩ := hd e
    exact ⟨x, y, hne, hed⟩
  choose s t hne hed using ep
  have simple : Function.Injective (fun e => ({s e, t e} : Finset Q)) := by
    intro e f h
    apply inj
    rw [hed e, hed f]
    exact h
  have no_tri' : ¬ ∃ a b c : Q, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (∃ e₁, ({s e₁, t e₁} : Finset Q) = {a, b}) ∧
      (∃ e₂, ({s e₂, t e₂} : Finset Q) = {b, c}) ∧
      (∃ e₃, ({s e₃, t e₃} : Finset Q) = {a, c}) := by
    simpa only [← hed] using no_tri
  have hd_path : ∀ e : E, ∃ x y : Q, x ≠ y ∧ edge e = {x, y} ∧
      ∃ γ : Path (x : ℝ²) (y : ℝ²), Function.Injective γ ∧ curve e = range γ ∧
        ∀ v : Q, (v : ℝ²) ∈ curve e → v ∈ edge e := by
    intro e
    obtain ⟨x, y, hxy, he, hc, hv⟩ := hd e
    refine ⟨x, y, hxy, he, Path.segment x.val y.val, ?_, hc.trans (Path.range_segment _ _).symm, hv⟩
    exact (AffineMap.lineMap_injective ℝ (fun h => hxy (Subtype.ext h))).comp Subtype.val_injective
  obtain ⟨B, C, hB, hC, hBB, hCC, ht⟩ := split_drawing Q edge curve hd_path cross
  have touch (e : E) (v : Q) : ¬ Disjoint (C e) (B v) ↔ s e = v ∨ t e = v := by
    rw [ht, hed e, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.imp Eq.symm Eq.symm
    · exact fun h => h.imp Eq.symm Eq.symm
  have hcardQ : Fintype.card Q = Q.card := Fintype.card_coe Q
  have hQ3 : 3 ≤ Fintype.card Q := by omega
  have hres := grid_patch_bound hQ3 s t hne simple no_tri' B C hB hC hBB hCC touch
  rwa [hcardQ] at hres

end SplitDrawing

end Erdos99H1Grid

namespace Erdos99H1Geom

lemma mem_unit_segment_endpoints {A : Finset ℝ²}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {x y v : ℝ²} (hx : x ∈ A) (hy : y ∈ A) (hv : v ∈ A)
    (hd : dist x y = 1) (hseg : v ∈ segment ℝ x y) :
    v = x ∨ v = y := by
  by_contra! hne
  have hsum : dist x v + dist v y = 1 := by
    rw [OMA.R_Erdos99_erdos_99_R3.dist_add_dist_of_mem_segment hseg, hd]
  have h1 : 1 ≤ dist x v := hsep x hx v hv hne.1.symm
  have h2 : 1 ≤ dist v y := hsep v hv y hy hne.2
  linarith

lemma inter_segment_shared_endpoint {u v₁ v₂ z : ℝ²}
    (hv₁ : dist u v₁ = 1) (hv₂ : dist u v₂ = 1) (hne : v₁ ≠ v₂)
    (hz₁ : z ∈ segment ℝ u v₁) (hz₂ : z ∈ segment ℝ u v₂) :
    z = u := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ := hz₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, heq⟩ := hz₂
  have hsub₁ : (a₁ • u + b₁ • v₁) - u = b₁ • (v₁ - u) := by
    calc (a₁ • u + b₁ • v₁) - u = (a₁ • u + b₁ • v₁) - (a₁ + b₁) • u := by rw [hab₁, one_smul]
      _ = b₁ • (v₁ - u) := by rw [add_smul, smul_sub]; abel
  have hsub₂ : (a₂ • u + b₂ • v₂) - u = b₂ • (v₂ - u) := by
    calc (a₂ • u + b₂ • v₂) - u = (a₂ • u + b₂ • v₂) - (a₂ + b₂) • u := by rw [hab₂, one_smul]
      _ = b₂ • (v₂ - u) := by rw [add_smul, smul_sub]; abel
  have hvec : b₂ • (v₂ - u) = b₁ • (v₁ - u) := by
    rw [← hsub₂, heq, hsub₁]
  have hn₁ : ‖v₁ - u‖ = 1 := by rw [← dist_eq_norm, dist_comm, hv₁]
  have hn₂ : ‖v₂ - u‖ = 1 := by rw [← dist_eq_norm, dist_comm, hv₂]
  have hb_eq : b₂ = b₁ := by
    have hnorm := congrArg (‖·‖) hvec
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hb₂, Real.norm_of_nonneg hb₁, hn₁, hn₂,
      mul_one, mul_one] at hnorm
    exact hnorm
  by_cases hb0 : b₁ = 0
  · have ha1 : a₁ = 1 := by linarith
    rw [ha1, hb0, one_smul, zero_smul, add_zero]
  · rw [hb_eq] at hvec
    have hdiff : v₂ - u = v₁ - u := by
      have := congrArg (b₁⁻¹ • ·) hvec
      rwa [smul_smul, inv_mul_cancel₀ hb0, one_smul, smul_smul, inv_mul_cancel₀ hb0, one_smul]
        at this
    exact (hne (sub_left_inj.mp hdiff.symm)).elim

end Erdos99H1Geom

end

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3.H1 := by
  classical
  intro n hn A hcard hsep htri
  have htri_eq : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, Erdos99.FormsEquilateralTriangle p q r := htri
  let P_A : Finset (A × A) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun z : A × A => dist (z.1 : ℝ²) (z.2 : ℝ²) = 1)
  have hcard_PA : ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card = P_A.card := by
    symm
    apply Finset.card_bij (fun (z : A × A) _ => ((z.1 : ℝ²), (z.2 : ℝ²)))
    · intro z hz
      have hd : dist (z.1 : ℝ²) (z.2 : ℝ²) = 1 := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨z.1.2, z.2.2⟩, hd⟩
    · intro z₁ _ z₂ _ heq
      exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))
    · intro w hw
      obtain ⟨hw_prod, hwd⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw_prod
      exact ⟨(⟨w.1, hw1⟩, ⟨w.2, hw2⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hwd⟩,
        rfl⟩
  let U : Finset (Finset A) := P_A.image (fun z : A × A => ({z.1, z.2} : Finset A))
  have hPA_two_U : P_A.card = 2 * U.card := by
    have hfib := Finset.card_eq_sum_card_image (fun z : A × A => ({z.1, z.2} : Finset A)) P_A
    rw [hfib]
    have htwo : ∀ u ∈ U, (P_A.filter (fun z : A × A => ({z.1, z.2} : Finset A) = u)).card = 2 := by
      intro u hu
      obtain ⟨⟨x, y⟩, hxy_mem, rfl⟩ := Finset.mem_image.mp hu
      have hd : dist (x : ℝ²) (y : ℝ²) = 1 := (Finset.mem_filter.mp hxy_mem).2
      have hxy : x ≠ y := by
        intro h; subst h; simp at hd
      have hset : P_A.filter (fun z : A × A => ({z.1, z.2} : Finset A) = {x, y}) =
          {(x, y), (y, x)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, P_A]
        constructor
        · rintro ⟨hab_d, hab_eq⟩
          have hab_ne : a ≠ b := by intro h; subst h; simp at hab_d
          have ha_mem : a = x ∨ a = y := by
            have : a ∈ ({a, b} : Finset A) := by simp
            simpa [hab_eq] using this
          have hb_mem : b = x ∨ b = y := by
            have : b ∈ ({a, b} : Finset A) := by simp
            simpa [hab_eq] using this
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
          · exact (hab_ne rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hab_ne rfl).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hd, rfl⟩
          · exact ⟨by rw [dist_comm]; exact hd, Finset.pair_comm a b⟩
      rw [hset, Finset.card_pair]
      intro h; exact hxy (congrArg Prod.fst h)
    calc ∑ u ∈ U, (P_A.filter (fun z : A × A => ({z.1, z.2} : Finset A) = u)).card
        = ∑ _u ∈ U, 2 := Finset.sum_congr rfl htwo
      _ = 2 * U.card := by simp [mul_comm]
  have hU_endpoints : ∀ e : U, ∃ x y : A, x ≠ y ∧ e.val = {x, y} ∧ dist (x : ℝ²) (y : ℝ²) = 1 := by
    intro e
    obtain ⟨⟨x, y⟩, hxy_mem, heq⟩ := Finset.mem_image.mp e.2
    have hd : dist (x : ℝ²) (y : ℝ²) = 1 := (Finset.mem_filter.mp hxy_mem).2
    have hxy : x ≠ y := by intro h; subst h; simp at hd
    exact ⟨x, y, hxy, heq.symm, hd⟩
  choose ex ey he_ne he_eq he_dist using hU_endpoints
  let edge : U → Finset A := fun e => e.val
  let curve : U → Set ℝ² := fun e => segment ℝ (ex e : ℝ²) (ey e : ℝ²)
  have hd_prop : ∀ e : U, ∃ x y : A, x ≠ y ∧ edge e = {x, y} ∧
      curve e = segment ℝ (x : ℝ²) (y : ℝ²) ∧
      ∀ v : A, (v : ℝ²) ∈ curve e → v ∈ edge e := by
    intro e
    refine ⟨ex e, ey e, he_ne e, he_eq e, rfl, ?_⟩
    intro v hv
    have hmem := Erdos99H1Geom.mem_unit_segment_endpoints hsep (ex e).2 (ey e).2 v.2 (he_dist e) hv
    dsimp only [edge]
    rw [he_eq e]
    rcases hmem with h1 | h2
    · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h1))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h2)))
  have hinj : Function.Injective edge := Subtype.val_injective
  have hno_tri : ¬ ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (∃ e₁, edge e₁ = {a, b}) ∧ (∃ e₂, edge e₂ = {b, c}) ∧ (∃ e₃, edge e₃ = {a, c}) := by
    rintro ⟨a, b, c, hab, hbc, hac, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩⟩
    have pair_dist : ∀ (e : U) (p q : A), edge e = {p, q} → p ≠ q → dist (p : ℝ²) (q : ℝ²) = 1 := by
      intro e p q hpq hpq_ne
      have h1 : ex e = p ∨ ex e = q := by
        have : ex e ∈ edge e := by dsimp only [edge]; rw [he_eq e]; simp
        simpa [hpq] using this
      have h2 : ey e = p ∨ ey e = q := by
        have : ey e ∈ edge e := by dsimp only [edge]; rw [he_eq e]; simp
        simpa [hpq] using this
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (he_ne e (h1.trans h2.symm)).elim
      · rw [← h1, ← h2]; exact he_dist e
      · rw [← h2, ← h1, dist_comm]; exact he_dist e
      · exact (he_ne e (h1.trans h2.symm)).elim
    exact htri ⟨a.1, a.2, b.1, b.2, c.1, c.2,
      pair_dist e₁ a b he₁ hab, pair_dist e₂ b c he₂ hbc, pair_dist e₃ a c he₃ hac⟩
  have hcross : ∀ e f : U, e ≠ f → curve e ∩ curve f ⊆
      Subtype.val '' ((edge e ∩ edge f : Finset A) : Set A) := by
    intro e f hef z ⟨hze, hzf⟩
    by_cases hdis : Disjoint (edge e) (edge f)
    · have h4 : ∀ u ∈ edge e, ∀ v ∈ edge f, (u : ℝ²) ≠ (v : ℝ²) := by
        intro u hu v hv huv
        exact Finset.disjoint_left.mp hdis hu ((Subtype.ext huv) ▸ hv)
      have hx1 : ex e ∈ edge e := by dsimp only [edge]; rw [he_eq e]; simp
      have hy1 : ey e ∈ edge e := by dsimp only [edge]; rw [he_eq e]; simp
      have hx2 : ex f ∈ edge f := by dsimp only [edge]; rw [he_eq f]; simp
      have hy2 : ey f ∈ edge f := by dsimp only [edge]; rw [he_eq f]; simp
      have hseg_dis := OMA.R_Erdos99_erdos_99_R3.unit_segments_disjoint A hsep htri_eq
        (ex e).2 (fun _ => (ey e).2) (ey e).2 (ex f).2 (ey f).2 (he_dist e) (he_dist f)
        (h4 _ hx1 _ hx2) (h4 _ hx1 _ hy2) (h4 _ hy1 _ hx2) (h4 _ hy1 _ hy2)
      exact (Set.disjoint_left.mp hseg_dis hze hzf).elim
    · obtain ⟨u, hue, huf⟩ := Finset.not_disjoint_iff.mp hdis
      have other_of : ∀ (g : U), u ∈ edge g →
          ∃ v : A, u ≠ v ∧ edge g = {u, v} ∧ curve g = segment ℝ (u : ℝ²) (v : ℝ²) ∧
            dist (u : ℝ²) (v : ℝ²) = 1 := by
        intro g hug
        have hmem : u = ex g ∨ u = ey g := by
          dsimp only [edge] at hug; rw [he_eq g] at hug; simpa using hug
        rcases hmem with rfl | rfl
        · exact ⟨ey g, he_ne g, he_eq g, rfl, he_dist g⟩
        · refine ⟨ex g, (he_ne g).symm, (he_eq g).trans (Finset.pair_comm _ _), ?_, ?_⟩
          · dsimp only [curve]; rw [segment_symm]
          · rw [dist_comm]; exact he_dist g
      obtain ⟨v₁, huv₁, hed₁, hcur₁, hd₁⟩ := other_of e hue
      obtain ⟨v₂, huv₂, hed₂, hcur₂, hd₂⟩ := other_of f huf
      have hv₁₂ : (v₁ : ℝ²) ≠ (v₂ : ℝ²) := by
        intro hv
        have hveq : v₁ = v₂ := Subtype.ext hv
        subst hveq
        exact hef (hinj (hed₁.trans hed₂.symm))
      have hzu : z = (u : ℝ²) := Erdos99H1Geom.inter_segment_shared_endpoint hd₁ hd₂ hv₁₂
        (hcur₁ ▸ hze) (hcur₂ ▸ hzf)
      exact ⟨u, Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hue, huf⟩), hzu.symm⟩
  have hQ3 : 3 ≤ A.card := by omega
  have hmain := Erdos99H1Grid.straight_triangleFree_bound A hQ3 edge curve hd_prop hinj hno_tri hcross
  have hcardU : Fintype.card U = U.card := Fintype.card_coe U
  rw [hcard_PA, hPA_two_U, ← hcard]
  rw [hcardU] at hmain
  exact hmain
