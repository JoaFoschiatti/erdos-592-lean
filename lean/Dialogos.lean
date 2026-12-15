import Prefijos

/-!
# Diálogos con información que puede depender de todas las respuestas

El diálogo de una vista conserva su continuación tras una marca. Un
pedido con respuestas grandes se descompone en la elección del pedido
y del conjunto de respuestas por el Arquitecto y la elección de un
elemento de ese conjunto no vacío por el Constructor. La traducción
de los filtros se trata aparte.
-/
namespace Particion592.Interaccion
open Prefijos Reflejo

structure Senal where
  tiempo : Nat
  evento : Evento

abbrev Lista := List Senal

/-- Un diálogo es un árbol bien fundado, sin restricción de grado ni
cota uniforme para su longitud. -/
inductive Dialogo (V : Type) : Type 1 where
  | termina (e : Senal) (v : V)
  | marca (e : Senal) (sigue : Dialogo V)
  | elige (I : Type) (f : I → Dialogo V)
  | responde (I : Type) (h : Nonempty I) (f : I → Dialogo V)

/-- Una vista conserva la lista de sus eventos anteriores. -/
inductive Vista (V : Type) : Type 1 where
  | abierta (h : Lista) (j : Dialogo V)
  | cerrada (h : Lista) (v : V)

variable {V : Type}

def Vista.historia : Vista V → Lista
  | .abierta h _ | .cerrada h _ => h

def Vista.viva : Vista V → Bool
  | .abierta .. => true
  | .cerrada .. => false

inductive Camino : Dialogo V → Lista → V → Prop where
  | termina {s : Senal} {v : V} : Camino (.termina s v) [s] v
  | marca {s : Senal} {j : Dialogo V} {l : Lista} {v : V} :
      Camino j l v → Camino (.marca s j) (s::l) v
  | elige {I : Type} {f : I → Dialogo V} {l : Lista} {v : V} (i : I) :
      Camino (f i) l v → Camino (.elige I f) l v
  | responde {I : Type} {h : Nonempty I} {f : I → Dialogo V} {l : Lista} {v : V} (i : I) :
      Camino (f i) l v → Camino (.responde I h f) l v

def Vista.resto : Vista V → Lista → V → Prop
  | .abierta _ j, l, v => Camino j l v
  | .cerrada _ x, l, v => l=[] ∧ x=v

def Vista.posible (x : Vista V) (l : Lista) (v : V) : Prop :=
  ∃ r, l=x.historia++r ∧ x.resto r v

abbrev Criterio (V : Type) := Lista → Lista → V → V → Prop

def invertir (g : Criterio V) : Criterio V := fun x y a b => g y x b a

/-- El primer argumento después del criterio tiene el turno. -/
inductive Favorable : Criterio V → Vista V → Vista V → Prop where
  | fin {g : Criterio V} {h k : Lista} {v w : V} :
      g h k v w → Favorable g (.cerrada h v) (.cerrada k w)
  | elige {I : Type} {f : I → Dialogo V} {g : Criterio V} {h : Lista} {y : Vista V}
      (i : I) : Favorable g (.abierta h (f i)) y → Favorable g (.abierta h (.elige I f)) y
  | responde {I : Type} {f : I → Dialogo V} {g : Criterio V} {h : Lista} {y : Vista V}
      {ne : Nonempty I} : (∀ i, Favorable g (.abierta h (f i)) y) →
        Favorable g (.abierta h (.responde I ne f)) y
  | marca {g : Criterio V} {h : Lista} {j : Dialogo V} {y : Vista V} {s : Senal} :
      Favorable (invertir g) y (.abierta (h++[s]) j) →
        Favorable g (.abierta h (.marca s j)) y
  | termina {g : Criterio V} {h : Lista} {v : V} {y : Vista V} {s : Senal} :
      Favorable (invertir g) y (.cerrada (h++[s]) v) →
        Favorable g (.abierta h (.termina s v)) y

variable {g : Criterio V} {x y : Vista V} {s : Senal} {l h k : Lista} {v w : V}
variable {j : Dialogo V} {I : Type} {f : I → Dialogo V} {ne : Nonempty I}

theorem Favorable.solicita (p : Favorable g (.abierta h (.elige I f)) y) :
    ∃ i, Favorable g (.abierta h (f i)) y := by
  cases p with
  | elige i a => exact ⟨i,a⟩

theorem Favorable.permite (p : Favorable g (.abierta h (.responde I ne f)) y) :
    ∀ i, Favorable g (.abierta h (f i)) y := by
  cases p with
  | responde r => exact r

theorem Favorable.gira (p : Favorable g (.abierta h (.marca s j)) y) :
    Favorable (invertir g) y (.abierta (h++[s]) j) := by cases p;assumption

theorem Favorable.salida (p : Favorable g (.abierta h (.termina s v)) y) :
    Favorable (invertir g) y (.cerrada (h++[s]) v) := by cases p;assumption

theorem Favorable.ganada (p : Favorable g (.cerrada h v) (.cerrada k w)) : g h k v w := by
  cases p;assumption

theorem Favorable.activa (q : Favorable g x y) (f : y.viva=true) : x.viva=true := by
  cases q <;> first | rfl | contradiction

theorem Favorable.prolongar (q : Favorable g x y) :
    ∃ l t a b, x.posible l a ∧ y.posible t b ∧ g l t a b := by
  induction q with
  | @fin g h k v w s =>
    exact ⟨h,k,v,w,⟨[],(List.append_nil h).symm,rfl,rfl⟩,
      ⟨[],(List.append_nil k).symm,rfl,rfl⟩,s⟩
  | elige i _ ih =>
    obtain ⟨l,t,a,b,⟨r,p,e⟩,v,s⟩ := ih
    exact ⟨l,t,a,b,⟨r,p,Camino.elige i e⟩,v,s⟩
  | @responde I f g h y ne _ ih =>
    obtain ⟨i⟩ := ne
    obtain ⟨l,t,a,b,⟨r,p,e⟩,v,s⟩ := ih i
    exact ⟨l,t,a,b,⟨r,p,Camino.responde i e⟩,v,s⟩
  | @marca g h j y s _ ih =>
    obtain ⟨l,t,a,b,u,⟨r,p,e⟩,v⟩ := ih
    refine ⟨t,l,b,a,⟨s::r,?_,Camino.marca e⟩,u,v⟩
    simpa [Vista.historia] using p
  | @termina g h a y s _ ih =>
    obtain ⟨l,t,a',b,u,⟨r,p,e⟩,v⟩ := ih
    obtain ⟨rfl,rfl⟩ := (show r=[] ∧ a=b from e)
    exact ⟨t,l,a,a',⟨[s],by simpa [Vista.historia] using p,Camino.termina⟩,u,v⟩

/-- Descenso local al elegir una opción, contestar, emitir una marca o
terminar una vista. Los historiales pueden crecer en este descenso. -/
inductive Paso : Vista V → Vista V → Prop where
  | elige {I : Type} {f : I → Dialogo V} {h : Lista} (i : I) :
      Paso (.abierta h (f i)) (.abierta h (.elige I f))
  | responde {I : Type} {ne : Nonempty I} {f : I → Dialogo V} {h : Lista} (i : I) :
      Paso (.abierta h (f i)) (.abierta h (.responde I ne f))
  | marca {j : Dialogo V} {h : Lista} {e : Senal} :
      Paso (.abierta (h++[e]) j) (.abierta h (.marca e j))
  | termina {v : V} {h : Lista} {e : Senal} :
      Paso (.cerrada (h++[e]) v) (.abierta h (.termina e v))

theorem fundada : WellFounded (@Paso V) := by
  have base (h : Lista) (v : V) : Acc (@Paso V) (.cerrada h v) :=
    .intro _ (by intro y r;cases r)
  constructor
  intro x
  cases x with
  | cerrada h v => exact base h v
  | abierta h j =>
    induction j generalizing h with
    | termina e v =>
      apply Acc.intro
      intro y r
      cases r
      exact base _ _
    | marca e _ ih =>
      apply Acc.intro
      intro y r
      cases r
      exact ih _
    | elige I f ih =>
      apply Acc.intro
      intro y r
      cases r
      exact ih _ _
    | responde I ne f ih =>
      apply Acc.intro
      intro y r
      cases r
      exact ih _ _

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Favorable.prolongar
#print axioms Particion592.Interaccion.fundada
