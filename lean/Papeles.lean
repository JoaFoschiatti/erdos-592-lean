import DosAlturas

/-!
# Perfiles de una o dos capas en un vértice

Las ventanas v y u describen respectivamente los entrantes exteriores
al bloque elegido y los que quedan dentro de él. No es necesario que
la vista exterior sea la misma en ambas capas.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion.Espina
open Proceso Reflejo

inductive Papel where
  | vacio
  | solo (s : Senal)
  | lleno (v u : Ventana) (s : Senal)

def Papel.region : Papel → Banda
  | vacio => ∅
  | solo s => {s}
  | lleno v u s => v.con (u.con {s})

def Papel.lee : Papel → Adorno Forma
  | vacio => Fijo []
  | solo s => tono {s} total
  | lleno v u s => v.centro tam (enBloque u s)

def Orientan (i a b : Actor) (s t : Ventana) (x y : Banda) :=
  (Enmarca i a b s (t.con y) ∧ Enmarca i b a t x) ∨
  (Enmarca i b a t (s.con x) ∧ Enmarca i a b s y)

inductive Orientados (i a b : Actor) : Papel → Papel → Prop where
  | ninguno : Orientados i a b .vacio .vacio
  | uno {s} : Exclusiva i a b {s} → Orientados i a b (.solo s) .vacio
  | otro {s} : Exclusiva i b a {s} → Orientados i a b .vacio (.solo s)
  | ambos {s : Senal} {v w u t : Ventana} :
      s.evento.actor=i → s.evento.finaliza=false → s.evento.cede a=true → s.evento.cede b=true →
      Orientan i a b u t {s} {s} → Orientan i a b v w (u.con {s}) (t.con {s}) →
      Orientados i a b (.lleno v u s) (.lleno w t s)

variable {A B : Base} {a b : Ord}
  {M : Type} {u : M → ℕ} {i j k : Actor} {p q : A.P M}
  {s t : Ventana} {x y : A.R}

theorem Completo.acoplar (g : Completo A B u a)
    (r : Normal A u p) (h : Normal A u q) (d : Afin i j k A.U x y)
    (o : Orientan i j k s t x.zona y.zona) :
    Afin i j k B.U (g.op.lee p s x) (g.op.lee q t y) := by
  rcases o with ⟨z,w⟩|⟨z,w⟩
  · exact g.dos r h d z w
  exact (g.dos h r d.girar z w).girar

theorem Papel.acotada (v : Papel) : Acotado total v.lee v.region := by
  cases v with
  | vacio => rintro _ _ ⟨rfl,rfl⟩;exact ⟨rfl,by simp⟩
  | solo => exact fun _ _ e => e
  | lleno u t s => exact (en_bloque_acotado t s).centro _ _

theorem Papel.finita (v : Papel) : v.region.Finite := by
  cases v with
  | vacio => exact finite_empty
  | solo => exact finite_singleton _
  | lleno u t s => exact u.finita (t.finita (finite_singleton _))

theorem Papel.pocas (v : Papel) : Pocos v.lee := v.acotada.pocos v.finita

variable (L : Completo ordenar A peso a) (R : Completo A B tam b)

def montar : Papel → B.R
  | .vacio => blanca B.U
  | .solo s => tintar {s} (raiz L R)
  | .lleno v u s => R.op.lee (rama L) v (central L u s)

theorem zona_montar (v : Papel) : (montar L R v).zona=v.region := by
  cases v with
  | vacio | solo => rfl
  | lleno v u s =>
    rw [montar,R.op.zona,central,L.op.zona]
    rfl

theorem proyectar_raiz (v : Papel) : Proyecta (raiz L R) v.lee (montar L R v).juego := by
  have q := normal_raiz L R
  intro W E K w
  cases v with
  | vacio => exact sin_marcas q.cuenta q.transmite [] rfl E K w
  | solo s => exact tinta_proyecta (S:={s}) q.cuenta E K w
  | lleno v u s =>
    exact R.op.proy (normal_rama L) (Papel.lleno v u s).pocas (en_rama L u v s) E K w

theorem juntar_raiz {left right : Papel} (o : Orientados i j k left right) :
    Afin i j k B.U (montar L R left) (montar L R right) := by
  have q := normal_raiz L R
  cases o with
  | ninguno => exact Concierto.pasivo _
  | @uno s g =>
    have v := tinta_valida {s} q.transmite
    exact Concierto.unilateral v.1 v.2 g
  | @otro s g =>
    have v := tinta_valida {s} q.transmite
    exact (Concierto.unilateral v.1 v.2 g).girar
  | @ambos s v w u t a b c d int ext =>
    have h : Afin i j k ordenar.U (punto s) (punto s) :=
      hoja_compartida _ a b c d
    have z := L.acoplar normal_bruto normal_bruto h int
    apply R.acoplar (normal_rama L) (normal_rama L) z
    rw [L.op.zona,L.op.zona]
    exact ext

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.proyectar_raiz
#print axioms Particion592.Interaccion.Espina.juntar_raiz
