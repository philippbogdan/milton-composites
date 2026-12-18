import Milton.P9.PlanarPieces
import Milton.P9.PlanarInputs

/-!
# Pieces for the planar diagonal construction

Face i has transverse direction perp i. Each tile has two lanes.
The first has sign +1 and the second has sign -1. Each lane carries
two oblique bars at each end. A second family of bars runs in the
transverse direction through the gaps between consecutive half tiles.
-/

noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Milton.Bounds Set

def Size.block (g : Size) : Set Pt :=
  Icc (fun _ => g.b) (fun _ => g.M - g.b)

theorem Size.mem_block {g : Size} {x : Pt} :
    x ∈ g.block ↔ ∀ i, g.b ≤ x i ∧ x i ≤ g.M - g.b :=
  ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

theorem Size.core_block (g : Size) : g.core ⊆ g.block := by
  intro x hx
  apply Size.mem_block.mpr
  intro i
  have h := Size.mem_square.mp hx i
  unfold Size.w at h
  unfold Size.b Size.ρ
  constructor <;> linarith [g.pos]

namespace Diag
variable (g : Size)

def sgn (σ : Bool) : ℝ := if σ then -1 else 1
def shift (σ : Bool) : ℝ := if σ then 1/2 else 0
def center (σ u : Bool) : ℝ := shift σ + 1/4 + (if u then 1 else -1)/32
def cross (u : Bool) : ℝ := if u then 5*g.a/3 else 4*g.a/3
def height (β : Bool) : ℝ := if β then 8*g.a else -(8*g.a)
def η : ℝ := 1/g.M^2
def slope (e : Pt) (i : I) (σ β : Bool) := sgn σ + if β then η g * e i else 0
def midway (h : Fin (2*g.n-1)) : ℝ := ((h.val : ℝ)+1)/2

abbrev Patch := Option (I × Fin g.n × Bool)
abbrev Rod := (I × Fin g.n × Bool × Bool × Bool) ⊕ (I × Fin (2*g.n-1) × Bool)

def start (k : Fin g.n) (σ : Bool) : ℝ :=
  if k.val = 0 ∧ σ = false then 1/8 else k.val + shift σ + g.ρ/2

def stop (k : Fin g.n) (σ : Bool) : ℝ :=
  if k.val+1 = g.n ∧ σ = true then g.M + g.b' else k.val + shift σ + 1/2 - g.ρ/2

def collar (i : I) (k : Fin g.n) (σ : Bool) : Set Pt :=
  {x | |x i - g.M| ≤ g.b' ∧ x (perp i) ∈ Icc (start g k σ) (stop g k σ)}

def piece : Patch g → Set Pt
  | none => g.block
  | some (i,k,σ) => collar g i k σ

def oblique (e : Pt) (i : I) (k : Fin g.n) (σ u β : Bool) : Bar 2 :=
  let d := slope g e i σ β
  g.bar i d (g.M + height g β) (k.val + center σ u - d*g.M)

def link (i : I) (h : Fin (2*g.n-1)) (u : Bool) : Bar 2 :=
  g.bar (perp i) 0 (midway g h) (g.M + cross g u)

def rod (e : Pt) : Rod g → Bar 2
  | Sum.inl (i,k,σ,u,β) => oblique g e i k σ u β
  | Sum.inr (i,h,u) => link g i h u

def Ready (e : Pt) : Prop :=
  Layout g (piece g) (rod g e) 2 ∧
    ∀ E ∈ (Submodule.span ℝ {diagV e})ᗮᗮ, Moves g (piece g) (rod g e) E

end Diag
end Milton.P9.Planar
