import Acoplar

/-!
# Un paso conjunto del vértice activo ante dos historias favorables
-/

namespace Particion592.Interaccion
open Prefijos Reflejo
variable {V : Type} {s : Senal} {x y : Dialogo V} {h k : Lista} {p : Historia}
variable {i a b : Actor} {g j : Criterio V} {u v : Vista V}

theorem mover (e : Acopla i a b x y)
    (r : Rastro p (.abierta h x) (.abierta k y))
    (f : Favorable g (.abierta h x) u) (t : Favorable j (.abierta k y) v) :
    ∃ (o : Option Evento) (d : Duo V), actua i a b o ∧
      Enlaza i a b (agrega p o) d ∧ Baja d (.abierta h x,.abierta k y) ∧
      mantiene a o g d.1 u ∧ mantiene b o j d.2 v := by
  cases e with
  | @fin s w q endE =>
    refine ⟨some s.evento,(.cerrada (h++[s]) w,.cerrada (k++[s]) w),
      ⟨q,.inl endE⟩,⟨rastro_fin r,rfl⟩,.inl Paso.termina,?_,?_⟩
    · simpa [mantiene,Vista.viva,sigue,cambia,endE] using f.salida
    · simpa [mantiene,Vista.viva,sigue,cambia,endE] using t.salida
  | @izq s x y q endE ca cb z w =>
    refine ⟨some s.evento,(.abierta (h++[s]) x,.abierta k y),
      ⟨q,.inr (.inl ca)⟩,⟨rastro_izq r z,w⟩,.inl Paso.marca,?_,?_⟩
    · simpa [mantiene,Vista.viva,sigue,cambia,endE,ca] using f.gira
    · simpa [mantiene,Vista.viva,sigue,cambia,endE,cb] using t
  | @der s x y q endE ca cb z w =>
    refine ⟨some s.evento,(.abierta h x,.abierta (k++[s]) y),
      ⟨q,.inr (.inr cb)⟩,⟨rastro_der r z,w⟩,.inr ⟨rfl,Paso.marca⟩,?_,?_⟩
    · simpa [mantiene,Vista.viva,sigue,cambia,endE,ca] using f
    · simpa [mantiene,Vista.viva,sigue,cambia,endE,cb] using t.gira
  | @ambas s x y q endE ca cb w =>
    refine ⟨some s.evento,(.abierta (h++[s]) x,.abierta (k++[s]) y),
      ⟨q,.inr (.inl ca)⟩,⟨rastro_dos r,w⟩,.inl Paso.marca,?_,?_⟩
    · simpa [mantiene,Vista.viva,sigue,cambia,endE,ca] using f.gira
    · simpa [mantiene,Vista.viva,sigue,cambia,endE,cb] using t.gira
  | @pide1 I z y e =>
    obtain ⟨m,hf⟩ := f.solicita
    refine ⟨none,(.abierta h (z m),.abierta k y),trivial,
      ⟨?_,e m⟩,.inl (Paso.elige m),⟨rfl,hf⟩,⟨rfl,t⟩⟩
    exact fun _ _ _ _ a b => r _ _ _ _ (Camino.elige m a) b
  | @pide2 I z x e =>
    obtain ⟨m,ht⟩ := t.solicita
    refine ⟨none,(.abierta h x,.abierta k (z m)),trivial,
      ⟨?_,e m⟩,.inr ⟨rfl,Paso.elige m⟩,⟨rfl,f⟩,⟨rfl,ht⟩⟩
    exact fun _ _ _ _ a b => r _ _ _ _ a (Camino.elige m b)
  | @da1 I z _ y m e =>
    refine ⟨none,(.abierta h (z m),.abierta k y),trivial,
      ⟨?_,e⟩,.inl (Paso.responde m),⟨rfl,f.permite m⟩,⟨rfl,t⟩⟩
    exact fun _ _ _ _ a b => r _ _ _ _ (Camino.responde m a) b
  | @da2 I z _ x m e =>
    refine ⟨none,(.abierta h x,.abierta k (z m)),trivial,
      ⟨?_,e⟩,.inr ⟨rfl,Paso.responde m⟩,⟨rfl,f⟩,⟨rfl,t.permite m⟩⟩
    exact fun _ _ _ _ a b => r _ _ _ _ a (Camino.responde m b)

variable {d : Duo V}

theorem Enlaza.al_paso (h : Enlaza i a b p d) : d.1.viva=d.2.viva := by
  obtain ⟨x,y⟩ := d
  cases x <;> cases y <;> first | rfl | exact False.elim h.2

theorem Enlaza.mueve (e : Enlaza i a b p d) (vive : d.1.viva=true)
    (f : Favorable g d.1 u) (t : Favorable j d.2 v) :
    ∃ (o : Option Evento) (m : Duo V), actua i a b o ∧
      Enlaza i a b (agrega p o) m ∧ Baja m d ∧
      mantiene a o g m.1 u ∧ mantiene b o j m.2 v := by
  obtain ⟨x,y⟩ := d
  have vive' := e.al_paso.symm.trans vive
  cases x <;> cases y <;> try contradiction
  exact mover e.2 e.1 f t

theorem Enlaza.prefijo (e : Enlaza i a b p d) {l r : Lista} {x y : V}
    (iz : d.1.posible l x) (de : d.2.posible r y) :
    ∃ s, juntos l r=p++s := by
  obtain ⟨a,rfl,u⟩ := iz
  obtain ⟨b,rfl,v⟩ := de
  exact ⟨_,e.1 _ _ _ _ u v⟩

theorem Enlaza.cierra (e : Enlaza i a b p d) (fin : d.1.viva=false) :
    ∃ h k x, d.1=.cerrada h x ∧ d.2=.cerrada k x := by
  obtain ⟨x,y⟩ := d
  have fin' := e.al_paso.symm.trans fin
  cases x with
  | abierta => contradiction
  | cerrada h u =>
    cases y with
    | abierta => contradiction
    | cerrada k v =>
      have g : u=v := e.2
      subst v
      exact ⟨h,k,u,rfl,rfl⟩

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Enlaza.mueve
#print axioms Particion592.Interaccion.Enlaza.prefijo
