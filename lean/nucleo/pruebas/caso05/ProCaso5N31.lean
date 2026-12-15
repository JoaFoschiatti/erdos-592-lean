import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg31extra : Nat := tomaNumero% "datos/P5-31.extra"
noncomputable def pg31M : Mundo := presenta baseL 31 pg31extra

private noncomputable def pg31G : Grupo := tomaGrupo% "datos/P5-31.serie"
private theorem pg31Gf0 : pg31G.t.bien pg31M.n pg31M.w := by decide +kernel
private theorem pg31Gf1 : buscar pg31M pg31G.b pg31G.mascara pg31G.t.a pg31G.d.a pg31G.a := by decide +kernel
private theorem pg31Gf2 : buscar pg31M pg31G.b pg31G.mascara pg31G.t.b pg31G.d.b pg31G.l := by decide +kernel
private theorem pg31Gf3 : buscar pg31M pg31G.b pg31G.mascara pg31G.t.c pg31G.d.c pg31G.c := by decide +kernel
private theorem pg31Gf4 : enlaza pg31M pg31G.t pg31G.d 1 pg31G.u := by decide +kernel
private theorem pg31Gf5 : enlaza pg31M pg31G.t pg31G.d 2 pg31G.v := by decide +kernel
private theorem pg31Gf6 : enlaza pg31M pg31G.t pg31G.d 3 pg31G.w := by decide +kernel
private theorem reglaspg31G : Reglas pg31M pg31G :=
  ⟨pg31Gf0,pg31Gf1,pg31Gf2,pg31Gf3,pg31Gf4,pg31Gf5,pg31Gf6⟩

private noncomputable def pg31F : Placa := tomaPlaca% "datos/P5-31.placa"
private theorem pg31Ff0 : pg31F.normal := by decide +kernel
private theorem pg31Ff1 : sinLetras pg31F.n pg31F.nodos := by decide +kernel
private theorem pg31Ff2 : pg31F.giros := by decide +kernel
private theorem pg31Ff3 : seguidas pg31F.m pg31F.nodos pg31F.cola pg31F.reforzar := by decide +kernel
private theorem pg31Ff4 : presenteEn pg31F.n pg31F.nodos pg31F.pago pg31F.acierto := by decide +kernel
private theorem pg31Ff5 : presenteEn pg31F.n pg31F.nodos pg31F.falta pg31F.fallo := by decide +kernel
private theorem pg31Ff6 : buscar pg31M pg31G.b pg31G.mascara pg31F.idiomas pg31F.destinos pg31F.busqueda := by decide +kernel
private theorem pg31Ff7 : saltos pg31M pg31F.n pg31F.nodos pg31F.falta pg31F.idiomas pg31F.destinos := by decide +kernel
private theorem pg31Ff8 : bordes pg31M.n pg31F.n pg31G.t pg31F.nodos pg31F.pago pg31F.cola := by decide +kernel
private theorem pg31Ff9 : pg31F.publica := by decide +kernel
private theorem listapg31F : Lista pg31M pg31G pg31F :=
  ⟨pg31Ff0,pg31Ff1,pg31Ff2,pg31Ff3,pg31Ff4,pg31Ff5,pg31Ff6,pg31Ff7,pg31Ff8,pg31Ff9⟩

private noncomputable def pg31T : TablaProducto := tomaProducto% "datos/P5-31.prod"
private theorem pg31Tf0 : pg31M.w=28 := by decide +kernel
private theorem pg31Tf1 : acaba pg31M.n pg31T.t := by decide +kernel
private theorem pg31Tf2 : registro pg31M.m pg31T.inicio.cant pg31T.t pg31T.inicio.datos := by decide +kernel
private theorem pg31Tf3 : indica pg31M.m pg31T.lista pg31T.inicio.control := by decide +kernel
private theorem pg31Tf4 : carga pg31M.m pg31T.lista pg31T.t pg31T.v pg31T.completar := by decide +kernel
private theorem pg31Tf5 : buscar pg31M pg31T.b pg31T.mascara pg31T.t.a pg31T.d.x pg31T.da := by decide +kernel
private theorem pg31Tf6 : buscar pg31M pg31T.b pg31T.mascara pg31T.t.b pg31T.d.y pg31T.db := by decide +kernel
private theorem pg31Tf7 : enLetra pg31M pg31T.t pg31T.d 1 pg31T.uno := by decide +kernel
private theorem pg31Tf8 : enLetra pg31M pg31T.t pg31T.d 2 pg31T.dos := by decide +kernel
private theorem pg31Tf9 : enLetra pg31M pg31T.t pg31T.d 3 pg31T.tres := by decide +kernel
private theorem pg31Tf10 : porTres pg31M pg31T.t pg31T.v pg31T.d pg31T.separador := by decide +kernel
private theorem prodpg31T : Probada pg31M pg31T :=
  ⟨pg31Tf0,pg31Tf1,pg31Tf2,pg31Tf3,pg31Tf4,pg31Tf5,pg31Tf6,pg31Tf7,pg31Tf8,pg31Tf9,pg31Tf10⟩

private noncomputable def pg31Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-31-0.ped"
private theorem okpg31Y0 : pg31Y0.todas
    (Testigo.ver columnas pg31F.carta pg31T.inicio sinGiros) := by decide +kernel

private noncomputable def pg31Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-31-1.ped"
private theorem okpg31Y1 : pg31Y1.todas
    (Testigo.ver columnas pg31F.carta pg31T.inicio sinGiros) := by decide +kernel

private noncomputable def pg31Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-31-2.ped"
private theorem okpg31Y2 : pg31Y2.todas
    (Testigo.ver columnas pg31F.carta pg31T.inicio sinGiros) := by decide +kernel

private noncomputable def pg31Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-31-3.ped"
private theorem okpg31Y3 : pg31Y3.todas
    (Testigo.ver columnas pg31F.carta pg31T.inicio sinGiros) := by decide +kernel

private noncomputable def pg31Y4 : Coleccion Testigo := tomaTestigos% "datos/P5-31-4.ped"
private theorem okpg31Y4 : pg31Y4.todas
    (Testigo.ver columnas pg31F.carta pg31T.inicio sinGiros) := by decide +kernel

noncomputable def pg31Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg31Y0) (bancoP pg31Y1)) (Coleccion.rama (bancoP pg31Y2) (Coleccion.rama (bancoP pg31Y3) (bancoP pg31Y4))))

theorem pg31Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg31M A 31) :
    Acredita (Excepcion A columnas) pg31Banco := by
  have a := listapg31F.menu reglaspg31G (M:=A) h
  have u := prodpg31T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg31Y0) (aceptaP z a u (no_gira _) okpg31Y1)) (acreditar (aceptaP z a u (no_gira _) okpg31Y2) (acreditar (aceptaP z a u (no_gira _) okpg31Y3) (aceptaP z a u (no_gira _) okpg31Y4))))

#print axioms pg31Verificado

end Particion592.Nucleo.Caso5
