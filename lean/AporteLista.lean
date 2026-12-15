import UmbralesLista

/-!
# Las listas auxiliares multiplican el rango por el presupuesto

A cada nuevo presupuesto τ se le antepone un hijo de rango a. El
producto se toma en orden inverso al de las tareas de la lista.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Interaccion
open Proceso Proyecciones Rangos

variable {A Y : Type} {μ : Ultrafilter A} {e a b c r : Ord} {n : ℕ}
  {D : Modelos.Escalera e} {s : Y → Y → Prop} {u : A → A → Prop}
  {p : Proceso A} {l : Texto A} {S : Set Y} {V : Set (D.Lista A)}
  {d : D.Lista A → Set Y} {k : D.Lista A → Proceso Y}
  {x : Estado (Bosque D A) μ n}

theorem por_presupuesto (ha : 0<a) (hr : 0<r) (lt : c < b+a*r) :
    ∃ i : r.ToType, c < b+a*saldo i+a ∧ b+a*saldo i+a ≤ b+a*r := by
  obtain ⟨g,hg,le⟩ := (Ordinal.lt_add_iff (mul_pos ha hr).ne').mp lt
  have d := (Ordinal.lt_mul_iff_div_lt ha.ne').mp hg
  obtain ⟨i,z⟩ := por_saldo d
  have t : g < a*(g/a+1) := by
    rw [Ordinal.lt_mul_iff_div_lt ha.ne',← Order.succ_eq_add_one]
    exact Order.lt_succ _
  have w : g/a+1 ≤ r := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt d
  refine ⟨i,?_⟩
  rw [z,add_assoc,← show a*(g/a+1) = a*(g/a)+a by rw [mul_add,mul_one]]
  exact ⟨le.trans_lt ((add_lt_add_iff_left _).mpr t),add_le_add_right (mul_le_mul_right w _) _⟩

theorem corte_lista (m : Marco (D.compara u) s S d V b k) (l : Texto A) :
    Divide s (resto V d l) (bloque V d l) := by
  refine ⟨?_,(m.por_bloques l).orden⟩
  rintro j y ⟨v,hv,⟨w,t,b⟩,hy⟩
  exact ⟨v,hv,⟨(j,w)::t,b⟩,hy⟩

variable [Nonempty A]

theorem rango_lista (h : Cono l x) (e1 : fondo x r)
    (ha : 0<a) (g : Usa μ u a p)
    (largo : V ∈ terminado (Cierre.para_listas D) x)
    (m : Marco (D.compara u) s S d V b k) :
    let Z := (consumir (Cierre.para_listas D) p r x).ligar k
    (b+a*r=0 → Completa (resto V d l) Z) ∧
    Tramos s (resto V d l) (b+a*r) Z (bloque V d l) := by
  induction r using WellFoundedLT.induction generalizing x l with
  | ind r ih =>
    rcases eq_or_ne r 0 with z|z
    · subst r
      dsimp only
      rw [mul_zero,add_zero,consumir_cero]
      constructor
      · intro eq P t w
        have f : ∀ᶠ y in terminado (Cierre.para_listas D) x, P (k y) := t.pide w
        obtain ⟨v,hv,trasv,q⟩ := (Eventually.and largo (h.posterior.and f)).exists
        obtain ⟨y,hy,t⟩ := (m.vale _ hv).completa eq _ t q
        exact ⟨y,⟨v,hv,trasv,hy⟩,t⟩
      apply Tramos.por_dentro (corte_lista m l)
      intro c lt N P t w
      have f : ∀ᶠ y in terminado (Cierre.para_listas D) x, P (k y) := t.pide w
      obtain ⟨v,hv,⟨j,big,prim⟩,q⟩ := (Eventually.and largo ((h.grande N).and f)).exists
      exact ⟨j,big,b,lt,le_rfl,k v,q,(m.vale _ hv).subir (fun _ hy => ⟨v,hv,prim,hy⟩)⟩
    have hr := pos_iff_ne_zero.mpr z
    have pos : 0 < b+a*r := (mul_pos ha hr).trans_le le_add_self
    refine ⟨fun e => (pos.ne' e).elim,Tramos.por_dentro (corte_lista m l) ?_⟩
    intro c lt N P t w
    obtain ⟨i,low,high⟩ := por_presupuesto ha hr lt
    let J := recurso e1 (saldo_menor i)
    have serv : Sirve x (saldo i) J := servicio _ _
    rw [consumir_pos _ _ _ _ hr e1] at w
    let C := Cierre.para_listas (A:=A) D
    have sub : ∀ᶠ y : X (Bosque D A) μ (n+1) in J,
        P ((p.ligar (fun v => consumir C p (saldo i) (hijo y v))).ligar k) :=
      t.pide (t.elige w i)
    obtain ⟨y,hP,⟨lugar_y,_⟩,con⟩ := (sub.and
      ((serv.cuida (h.umbral N)).and (serv.resultado largo))).exists
    change lugar y ∈ cerca D.f _ l N at lugar_y
    obtain ⟨j,big,ini⟩ := por_entrada lugar_y
    refine ⟨j,big,_,low,high,_,hP,?_⟩
    rw [dos_ligar]
    apply g (D:=fun v => resto V d (agregar (lugar y) v)) con
    refine ⟨fun v _ => dentro ini v,fun _ _ _ _ lt => m.por_restos _ lt,?_⟩
    intro v hv
    obtain ⟨a1,a2⟩ := ih _ (saldo_menor i) (x:=hijo y v)
      (l:=agregar (lugar y) v) hv.1.2.2 hv.1.2.1 hv.2
    exact Rico.de_tramos a2 a1

theorem lista_aporta (h : Cono [] x) (e1 : fondo x r)
    (ha : 0<a) (g : Usa μ u a p) :
    Aporta (terminado (Cierre.para_listas D) x) (D.compara u)
      (fun w => Modelos.Escalera.cabecera w.val) (a*r)
      (consumir (Cierre.para_listas D) p r x) := by
  intro Y s S d V b k largo m
  obtain ⟨t,z⟩ := rango_lista h e1 ha g largo m
  have inc : resto V d [] ⊆ S := by
    rintro _ ⟨v,hv,_,q⟩
    exact m.cabe _ hv q
  refine ⟨?_,m.dividir (libre_lista u h).2,?_⟩
  · intro e P a w
    obtain ⟨v,hv,q⟩ := t e _ a w
    exact ⟨v,inc hv,q⟩
  intro c lt N P e w
  obtain ⟨j,big,i,lo,hi,q,u1,v⟩ := z.avanza _ lt N P e w
  refine ⟨j,big,i,lo,hi,q,u1,v.subir ?_⟩
  rintro y ⟨v,hv,⟨a,l,eq⟩,t⟩
  exact ⟨v,hv,by dsimp only;rw [eq,List.nil_append,Modelos.Escalera.cabecera],t⟩

end Particion592.Interaccion
#print axioms Particion592.Interaccion.lista_aporta
