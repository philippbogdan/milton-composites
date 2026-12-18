import Milton.P9.PlanarLayout

/-!
# A collar on each face for one retained stress

Two rectangular arms at the upper vertex carry the translations
of the corresponding collars. Their common opening is bridged by
two bars with direction (1,-1).
-/

noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Set
variable (g : Size) (S : V 2)

def p (i : I) := S.val (i,i)
def t := S.val (0,1)
def step := min (min 1 (|p S 0|/2)) (|p S 1|/2)
def η := step S / g.M^2
def slope (i : I) (β : Bool) :=
  if β then t S / p S i else (t S + η g S) / (p S i - η g S)

def height (β : Bool) := if β then 8*g.a else -(8*g.a)
def cut := 7*g.a/4
def center (u : Bool) := if u then 11*g.a/3 else 10*g.a/3

structure Allowed (B : ℝ) : Prop where
  two : 2 ≤ B
  small : 20*B*g.a ≤ 1/100
  pos : 0 < η g S
  pivot : ∀ i, p S i ≠ 0 ∧ p S i + t S ≠ 0 ∧ p S i - η g S ≠ 0
  slopes : ∀ i β, |slope g S i β| ≤ B

abbrev Patch := Option (I × Bool)
abbrev Rod := (I × Fin g.n × Bool) ⊕ Bool

def collar (i : I) : Set Pt :=
  {x | |x i - g.M| ≤ g.b' ∧ x (perp i) ∈ Icc (1/8) (g.M-1/8)}

def arm (i : I) : Set Pt :=
  if i = 0 then
    {x | x 0-g.M ∈ Icc (cut g+g.ρ/2) (4*g.a) ∧ x 1-g.M ∈ Icc (-1/8) (4*g.a)}
  else
    {x | x 0-g.M ∈ Icc (-1/8) (cut g-g.ρ/2) ∧ x 1-g.M ∈ Icc g.a (4*g.a)}

def piece : Patch → Set Pt
  | none => g.block
  | some (i,false) => collar g i
  | some (i,true) => arm g i

def oblique (i : I) (k : Fin g.n) (β : Bool) : Bar 2 :=
  let d := slope g S i β
  g.bar i d (g.M + height g β) (k.val + 1/2 - d*g.M)

def link (u : Bool) : Bar 2 := g.bar 0 (-1) (g.M + cut g) (2*g.M + center g u)

def rod : Rod g → Bar 2
  | Sum.inl (i,k,β) => oblique g S i k β
  | Sum.inr u => link g u

def Ready (B : ℝ) : Prop :=
  Layout g (piece g) (rod g S) B ∧
    ∀ E ∈ (Submodule.span ℝ {S})ᗮ, Moves g (piece g) (rod g S) E

end Milton.P9.Planar.Single
