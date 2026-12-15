import UnaRama

/-!
# Operadores de repetición y de paso

El parámetro d de un operador es el incremento en la altura ordinal.
Un proceso de rango a pasa a rango a por ω elevado a d. En el paso por
una sola rama, d es cero y se conserva el rango. El último parámetro
indica si el operador puede añadir señales privadas en torno al centro.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Interaccion.Espina
open Proceso Reflejo

structure Base where
  V : Type
  r : V → V → Prop
  total : Modelos.Compara r
  U : Ultrafilter V
  f : V → ℕ
  libre : Libre U r f

abbrev Base.P (A : Base) (M : Type) := Aux A.V (List M)
abbrev Base.R (A : Base) := Rama A.V

def Base.alto (A : Base) {M : Type} (a : Ord) (p : A.P M) :=
  Aporta A.U A.r A.f a (Aux.olvida p)

structure Normal {M : Type} (A : Base) (u : M → ℕ) (p : A.P M) : Prop where
  cuenta : Cuenta p (peso_lista u)
  transmite : (Aux.olvida p).transmite A.U

def alcance (b : Bool) (s : Ventana) (U : Banda) := if b then s.con U else U

structure Operador {M : Type} (A B : Base) (u : M → ℕ) (d : Ord) (b : Bool) where
  produce : A.P M → B.P M
  lee : A.P M → Ventana → A.R → B.R
  normal : ∀ {p}, Normal A u p → Normal B u (produce p)
  eleva : ∀ {p a}, 0<a → A.alto a p → B.alto (a*ω^d) (produce p)
  zona : ∀ p s x, (lee p s x).zona = alcance b s x.zona
  valida : ∀ {p x}, Normal A u p → x.valida A.U → ∀ s, (lee p s x).valida B.U
  proy : ∀ {p x s P}, Normal A u p → Pocos (s.centro u P) →
    Proyecta p (s.centro u P) x.juego → Proyecta (produce p) (s.centro u P) (lee p s x).juego

structure Simple {M : Type} (A B : Base) (u : M → ℕ) (d : Ord) where
  uno : Operador A B u 0 false
  todos : Operador A B u d true
  paso : ∀ {i a b p q s t x y}, Normal A u p → Normal A u q → Afin i a b A.U x y →
    Afin i a b B.U (uno.lee p s x) (uno.lee q t y)
  unoMuchos : ∀ {i a b p q s t x y}, Normal A u p → Normal A u q → Afin i a b A.U x y →
    Enmarca i a b s y.zona → Afin i a b B.U (todos.lee p s x) (uno.lee q t y)

structure Completo {M : Type} (A B : Base) (u : M → ℕ) (d : Ord) where
  op : Operador A B u d true
  dos : ∀ {i a b p q s t x y}, Normal A u p → Normal A u q → Afin i a b A.U x y →
    Enmarca i a b s (t.con y.zona) → Enmarca i b a t x.zona →
    Afin i a b B.U (op.lee p s x) (op.lee q t y)

variable {M : Type} {u : M → ℕ} {A B C : Base} {d e : Ord}
    {b b' : Bool} {S T : Banda} {s : Ventana}

theorem dentro (b : Bool) (s : Ventana) (S : Banda) : S ⊆ alcance b s S := by
  cases b
  · exact Subset.rfl
  exact fun _ t => Or.inl (Or.inr t)

theorem mismo_alcance (b' b : Bool) (s : Ventana) (S : Banda) :
    alcance b' s (alcance b s S) = alcance (b' || b) s S := by
  cases b' <;> cases b <;> try rfl
  ext x
  simp only [Bool.or_true,alcance,↓reduceIte,Ventana.con,marco,mem_union]
  tauto

def neutro (A : Base) (u : M → ℕ) (b : Bool) : Operador A A u 0 b where
  produce p := p
  lee _ s x := ⟨x.juego,alcance b s x.zona⟩
  normal h := h
  eleva := by intro p a _ e;rw [opow_zero,mul_one];exact e
  zona _ _ _ := rfl
  valida g h t := ⟨senales_mono h.1 (dentro b t _),h.2⟩
  proy _ _ e := e

def simpleCero (A : Base) (u : M → ℕ) : Simple A A u 0 where
  uno := neutro _ _ false
  todos := neutro _ _ true
  paso _ _ h := h
  unoMuchos _ _ h _ := h.ampliar (dentro true _ _) Subset.rfl

def cero (A : Base) (u : M → ℕ) : Completo A A u 0 where
  op := neutro _ _ true
  dos _ _ h _ _ := h.ampliar (dentro true _ _) (dentro true _ _)

namespace Operador
def luego (F : Operador A B u d b) (G : Operador B C u e b') {c : Ord} (equi : d+e=c) :
    Operador A C u c (b' || b) where
  produce p := G.produce (F.produce p)
  lee p s x := G.lee (F.produce p) s (F.lee p s x)
  normal h := G.normal (F.normal h)
  eleva := by
    intro p a pos r
    rw [← equi,opow_add,← mul_assoc]
    exact G.eleva (mul_pos pos (opow_pos _ omega0_pos)) (F.eleva pos r)
  zona p s x := by rw [G.zona,F.zona,mismo_alcance]
  valida g h t := G.valida (F.normal g) (F.valida g h t) t
  proy h f q := G.proy (F.normal h) f (F.proy h f q)

end Operador

def Simple.luego (F : Simple A B u d) (G : Simple B C u e) : Simple A C u (d+e) where
  uno := F.uno.luego G.uno (add_zero _)
  todos := F.todos.luego G.todos rfl
  paso g h m := G.paso (F.uno.normal g) (F.uno.normal h) (F.paso g h m)
  unoMuchos := by
    intro i a b p q s t x y g h m w
    apply G.unoMuchos (F.todos.normal g) (F.uno.normal h) (F.unoMuchos g h m w)
    rw [F.uno.zona]
    exact w

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.Simple.luego
