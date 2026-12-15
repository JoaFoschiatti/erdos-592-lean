import Turnos

/-!
# De las fases a las tres lecturas simultáneas

Se codifican también los finales. El de C es la doble artificial del
perfil. La cola AB hasta el final de B se considera una fase de cotas
libres y la terminación de A, una última doble. Esas tres acciones se
restan del número de fases cuando se calcula el coste.
-/

namespace Particion592.Reflejo

/-- Los argumentos de una terna ordenada a,b,c son, en este orden, las
listas aún pendientes en los pares ab, ac y bc. -/
inductive Fases : Actor → Actor → Actor → Bool → Diario → Diario → Diario → Nat → Prop where
  | ultima {a b c : Actor} {g : Bool} : Fases a b c g [(a,4)] [(a,4)] [] 1
  | primero {d o c : Actor} {g g' : Bool} {t l k z : Diario} {q r n : Nat} {p : Cota} :
      Hasta d o d o z → Fase p d o q r g g' z →
      Fases o c d g' ((o,r)::k) t l n →
      Fases d o c g (z++t) ((d,q)::l) ((o,r)::k) (n+1)
  | segundo {d o c : Actor} {g g' : Bool} {t l k z : Diario} {q r n : Nat} {p : Cota} :
      Hasta d o o d z → Fase p d o q r g g' z →
      Fases o c d g' ((o,r)::k) t l n →
      Fases o d c g (z++t) ((o,r)::k) ((d,q)::l) (n+1)

structure Comun (a b c : Actor) (u : Nat) (t l k : Diario) (n : Nat) (s : Diario) : Prop where
  empieza : Empieza a s
  turnos : cambios s
  limites : Rango s
  cuenta : t.length+l.length+k.length=s.length+n
  falta : n ≤ s.length
  activa : LeePar u (observar a b s) t
  lado1 : LeePar 0 (observar a c s) l
  lado2 : LeePar 0 (observar b c s) k

variable {a b c d o : Actor} {g g' : Bool} {t l k z s : Diario} {p : Cota}
variable {u q r n : Nat}

private theorem inicial (ne : Distintos a b c) (u : Nat) :
    Comun a b c u [(a,4)] [(a,4)] [] 1 [(a,3)] := by
  refine ⟨⟨3,[],rfl⟩,by trivial,?_,rfl,Nat.le_refl _,?_,?_,?_⟩
  · intro e h
    rw [List.mem_singleton] at h
    subst e
    simp
  · rw [show observar a b [(a,3)] = [(a,3)] by simp [observar]]
    exact .cierra (.inl rfl) .fin
  · rw [show observar a c [(a,3)] = [(a,3)] by simp [observar]]
    exact .cierra (.inl rfl) .fin
  rw [show observar b c [(a,3)] = [] by simp [observar,ne.ab,ne.ac]]
  exact .fin

private theorem paso (alt : Hasta d o a b z) (f : Fase p d o q r g g' z)
    (ne : Distintos a b c) (orden : Distintos d o c)
    (entra : recibe g u (z++t))
    (h : Comun o c d (pico (voz o (fisica p z))) ((o,r)::k) t l n s) :
    let y := fisica p z ++ s
    Empieza a y ∧ cambios y ∧ Rango y ∧
    (z++t).length+(((d,q)::l).length)+(((o,r)::k).length)=y.length+(n+1) ∧
    n+1 ≤ y.length ∧ LeePar u (observar a b y) (z++t) ∧
    LeePar 0 (observar d c y) ((d,q)::l) ∧ LeePar 0 (observar o c y) ((o,r)::k) := by
  have rg := f.activas.rango fun x => (f.topes x).1
  refine ⟨alt.inicia p s,alt.alternan ne.ab h.empieza h.turnos,rg.juntar h.limites,?_,?_,?_,?_,?_⟩
  · have num := h.cuenta
    simp only [fisica,List.length_append,List.length_cons,List.length_map] at num ⊢
    omega
  · have y := h.falta
    obtain ⟨v,m,hz⟩ := alt.cabeza
    simp only [fisica,List.length_append,List.length_map,hz,List.length_cons]
    omega
  · rw [observar_unir,alt.lectura]
    have eq : observar a b s = observar o d s := by
      rcases alt.orden with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact observar_cambia _ _ _
      rfl
    rw [eq]
    exact f.activas.lee (alt.recibe_inicio entra) h.lado1
  · rw [observar_unir,alt.omitir orden,observar_cambia d c]
    exact LeePar.consumir (voz_de d rg) (alt.actuo p) (by simpa using f.debe) h.lado2
  rw [observar_unir,alt.omitir orden]
  exact LeePar.pendiente (voz_de o rg) (by simpa using h.activa)

theorem Fases.juntar (h : Fases a b c g t l k n) (ne : Distintos a b c)
    (inicialmente : recibe g u t) : ∃ s, Comun a b c u t l k n s := by
  induction h generalizing u with
  | ultima => exact ⟨_,inicial ne u⟩
  | @primero d o c g g' t l k z q r n p alt f _ ih =>
    obtain ⟨s,hs⟩ := ih ne.ciclo (f.entrega k)
    obtain ⟨i,j,b,m,w,y,e,u⟩ := paso alt f ne ne inicialmente hs
    exact ⟨_,i,j,b,m,w,y,e,u⟩
  | @segundo d o c g g' t l k z q r n p alt f _ ih =>
    obtain ⟨s,hs⟩ := ih ne.giro.ciclo (f.entrega k)
    obtain ⟨i,j,b,m,w,y,e,v⟩ := paso alt f ne ne.giro inicialmente hs
    exact ⟨_,i,j,b,by omega,w,y,v,e⟩

def corresponde (a b : Actor) (w : List Nat) (l : Diario) :=
  alterna a b l ∧ l.map Prod.snd = [4,4] ++ w ++ [4,4]

theorem corresponde.largo {w : List Nat} (h : corresponde a b w l) :
    l.length = w.length+4 := by
  have e := congrArg List.length h.2
  simp only [List.length_map,List.length_cons,List.length_append,List.length_nil] at e
  omega

theorem Fases.realizar {D : Nat} {w : List Nat}
    (h : Fases 0 1 2 false t l k n) (tope : n≤D+3)
    (ht : corresponde 0 1 w t) (hl : corresponde 0 2 w l) (hk : corresponde 1 2 w k) :
    realizable w D := by
  have v : recibe false 0 t := by
    cases t with
    | nil => rfl
    | cons => exact .inr ⟨Nat.zero_le _,by simp⟩
  obtain ⟨s,q⟩ := h.juntar ⟨by decide,by decide,by decide⟩ v
  refine ⟨s,q.turnos,q.limites,?_,?_⟩
  · intro x y xy
    have pos : (x=0 ∧ y=1) ∨ (x=0 ∧ y=2) ∨ (x=1 ∧ y=2) := by
      have hv : x.val < y.val := xy
      simp only [Fin.ext_iff]
      change (x.val=0 ∧ y.val=1) ∨ (x.val=0 ∧ y.val=2) ∨ (x.val=1 ∧ y.val=2)
      omega
    rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact q.activa.vista ht.1 ht.2
    · exact q.lado1.vista hl.1 hl.2
    exact q.lado2.vista hk.1 hk.2
  unfold coste
  have e := q.cuenta
  rw [ht.largo,hl.largo,hk.largo] at e
  omega

end Particion592.Reflejo
#print axioms Particion592.Reflejo.Fases.realizar
