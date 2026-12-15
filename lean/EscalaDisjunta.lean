import Torres

/-!
# Activar índices diferentes de una misma sucesión de torres

Cada vista puede activar una sola de las torres, con paso por una sola
rama en todas las demás. En dos índices distintos, al activar la torre
inferior la vista exterior solo pide el bloque central. Al activar la
superior la vista interior ya tiene desplegadas sus dos bandas.
-/
noncomputable section
open Set Filter Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Interaccion.Espina
open Reflejo

variable {M : Type} {A B C : Base} {u : M → ℕ} {e : ℕ → Ord} {n : ℕ}

structure Sucesion (A B : Base) (u : M → ℕ) (e : ℕ → Ord) (n : ℕ) where
  pasa : Operador A B u 0 false
  activa : ∀ j : Fin n, Operador A B u (e j.val) true
  junta : ∀ {i a b p q s t x y}, Normal A u p → Normal A u q → Afin i a b A.U x y →
    Afin i a b B.U (pasa.lee p s x) (pasa.lee q t y)
  una : ∀ j, ∀ {i a b p q s t x y}, Normal A u p → Normal A u q → Afin i a b A.U x y →
    Enmarca i a b s y.zona →
    Afin i a b B.U ((activa j).lee p s x) (pasa.lee q t y)
  dos : ∀ j k, k<j → ∀ {i a b p q s t x y}, Normal A u p → Normal A u q → Afin i a b A.U x y →
    Enmarca i a b s (t.con y.zona) → Enmarca i b a t x.zona →
    Afin i a b B.U ((activa j).lee p s x) ((activa k).lee q t y)

def vacia (A : Base) (u : M → ℕ) (e : ℕ → Ord) : Sucesion A A u e 0 where
  pasa := neutro A u false
  activa j := Fin.elim0 j
  junta _ _ g := g
  una j := Fin.elim0 j
  dos j := Fin.elim0 j

def agregar (p : Sucesion A B u e n) (f : Simple B C u (e n)) :
    (j : Fin (n+1)) → Operador A C u (e j.val) true :=
  Fin.lastCases (motive:=fun j => Operador A C u (e j.val) true)
    (p.pasa.luego f.todos (zero_add _))
    (fun j => (p.activa j).luego f.uno (add_zero _))

def Sucesion.siguiente (l : Sucesion A B u e n) (f : Simple B C u (e n)) :
    Sucesion A C u e (n+1) where
  pasa := l.pasa.luego f.uno (add_zero _)
  activa := agregar l f
  junta h k g := f.paso (l.pasa.normal h) (l.pasa.normal k) (l.junta h k g)
  una := by
    intro j i a b p q s t x y h k g m
    cases j using Fin.lastCases with
    | last =>
      rw [agregar,Fin.lastCases_last]
      apply f.unoMuchos (l.pasa.normal h) (l.pasa.normal k) (l.junta h k g)
      rw [l.pasa.zona]
      exact m
    | cast j =>
      rw [agregar,Fin.lastCases_castSucc]
      exact f.paso ((l.activa j).normal h) (l.pasa.normal k) (l.una j h k g m)
  dos := by
    intro j k lt i a b p q s t x y h r g z v
    cases k using Fin.lastCases with
    | last => exact ((not_lt_of_ge (Fin.le_last _)) lt).elim
    | cast k =>
      cases j using Fin.lastCases with
      | last =>
        simp only [agregar,Fin.lastCases_last,Fin.lastCases_castSucc]
        have c := (l.una k (s:=t) (t:=s) r h g.girar v).girar
        apply f.unoMuchos (l.pasa.normal h) ((l.activa k).normal r) c
        rw [(l.activa k).zona]
        exact z
      | cast j =>
        simp only [agregar,Fin.lastCases_castSucc]
        exact f.paso ((l.activa j).normal h) ((l.activa k).normal r)
          (l.dos _ _ (Fin.castSucc_lt_castSucc_iff.mp lt) h r g z v)

def alturas (e : ℕ → Ord) : ℕ → Ord
  | 0 => 0
  | n+1 => alturas e n + e n

structure Lote (A : Base) (a : Ord) (u : M → ℕ) (e : ℕ → Ord) (n : ℕ) where
  B : Base
  orden : Mide (a+alturas e n) B
  sistemas : Sucesion A B u e n

theorem sistema_finito {a : Ord} (o : Mide a A) (u : M → ℕ)
    (q : ∀ n, (e n).card ≤ ℵ₀) (n : ℕ) : Nonempty (Lote A a u e n) := by
  induction n with
  | zero =>
    refine ⟨A,?_,vacia _ _ _⟩
    rw [alturas,add_zero];exact o
  | succ n ih =>
    obtain ⟨B,m,s⟩ := ih
    obtain ⟨C,z,t⟩ := torre_contable m u (q n)
    refine ⟨C,?_,s.siguiente t⟩
    rw [alturas,← add_assoc];exact z

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.sistema_finito
