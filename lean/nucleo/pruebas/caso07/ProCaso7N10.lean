import LocCaso7
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg10extra : Nat := tomaNumero% "datos/P7-10.extra"
noncomputable def pg10M : Mundo := presenta baseL 10 pg10extra

private noncomputable def pg10G : Grupo := tomaGrupo% "datos/P7-10.serie"
private theorem pg10Gf0 : pg10G.t.bien pg10M.n pg10M.w := by decide +kernel
private theorem pg10Gf1 : buscar pg10M pg10G.b pg10G.mascara pg10G.t.a pg10G.d.a pg10G.a := by decide +kernel
private theorem pg10Gf2 : buscar pg10M pg10G.b pg10G.mascara pg10G.t.b pg10G.d.b pg10G.l := by decide +kernel
private theorem pg10Gf3 : buscar pg10M pg10G.b pg10G.mascara pg10G.t.c pg10G.d.c pg10G.c := by decide +kernel
private theorem pg10Gf4 : enlaza pg10M pg10G.t pg10G.d 1 pg10G.u := by decide +kernel
private theorem pg10Gf5 : enlaza pg10M pg10G.t pg10G.d 2 pg10G.v := by decide +kernel
private theorem pg10Gf6 : enlaza pg10M pg10G.t pg10G.d 3 pg10G.w := by decide +kernel
private theorem reglaspg10G : Reglas pg10M pg10G :=
  ⟨pg10Gf0,pg10Gf1,pg10Gf2,pg10Gf3,pg10Gf4,pg10Gf5,pg10Gf6⟩

private noncomputable def pg10F : Placa := tomaPlaca% "datos/P7-10.placa"
private theorem pg10Ff0 : pg10F.normal := by decide +kernel
private theorem pg10Ff1 : sinLetras pg10F.n pg10F.nodos := by decide +kernel
private theorem pg10Ff2 : pg10F.giros := by decide +kernel
private theorem pg10Ff3 : seguidas pg10F.m pg10F.nodos pg10F.cola pg10F.reforzar := by decide +kernel
private theorem pg10Ff4 : presenteEn pg10F.n pg10F.nodos pg10F.pago pg10F.acierto := by decide +kernel
private theorem pg10Ff5 : presenteEn pg10F.n pg10F.nodos pg10F.falta pg10F.fallo := by decide +kernel
private theorem pg10Ff6 : buscar pg10M pg10G.b pg10G.mascara pg10F.idiomas pg10F.destinos pg10F.busqueda := by decide +kernel
private theorem pg10Ff7 : saltos pg10M pg10F.n pg10F.nodos pg10F.falta pg10F.idiomas pg10F.destinos := by decide +kernel
private theorem pg10Ff8 : bordes pg10M.n pg10F.n pg10G.t pg10F.nodos pg10F.pago pg10F.cola := by decide +kernel
private theorem pg10Ff9 : pg10F.publica := by decide +kernel
private theorem listapg10F : Lista pg10M pg10G pg10F :=
  ⟨pg10Ff0,pg10Ff1,pg10Ff2,pg10Ff3,pg10Ff4,pg10Ff5,pg10Ff6,pg10Ff7,pg10Ff8,pg10Ff9⟩

private noncomputable def pg10T : TablaProducto := tomaProducto% "datos/P7-10.prod"
private theorem pg10Tf0 : pg10M.w=28 := by decide +kernel
private theorem pg10Tf1 : acaba pg10M.n pg10T.t := by decide +kernel
private theorem pg10Tf2 : registro pg10M.m pg10T.inicio.cant pg10T.t pg10T.inicio.datos := by decide +kernel
private theorem pg10Tf3 : indica pg10M.m pg10T.lista pg10T.inicio.control := by decide +kernel
private theorem pg10Tf4 : carga pg10M.m pg10T.lista pg10T.t pg10T.v pg10T.completar := by decide +kernel
private theorem pg10Tf5 : buscar pg10M pg10T.b pg10T.mascara pg10T.t.a pg10T.d.x pg10T.da := by decide +kernel
private theorem pg10Tf6 : buscar pg10M pg10T.b pg10T.mascara pg10T.t.b pg10T.d.y pg10T.db := by decide +kernel
private theorem pg10Tf7 : enLetra pg10M pg10T.t pg10T.d 1 pg10T.uno := by decide +kernel
private theorem pg10Tf8 : enLetra pg10M pg10T.t pg10T.d 2 pg10T.dos := by decide +kernel
private theorem pg10Tf9 : enLetra pg10M pg10T.t pg10T.d 3 pg10T.tres := by decide +kernel
private theorem pg10Tf10 : porTres pg10M pg10T.t pg10T.v pg10T.d pg10T.separador := by decide +kernel
private theorem prodpg10T : Probada pg10M pg10T :=
  ⟨pg10Tf0,pg10Tf1,pg10Tf2,pg10Tf3,pg10Tf4,pg10Tf5,pg10Tf6,pg10Tf7,pg10Tf8,pg10Tf9,pg10Tf10⟩

private noncomputable def pg10Y0 : Coleccion Testigo := tomaTestigos% "datos/P7-10-0.ped"
private theorem okpg10Y0 : pg10Y0.todas
    (Testigo.ver columnas pg10F.carta pg10T.inicio sinGiros) := by decide +kernel

private noncomputable def pg10Y1 : Coleccion Testigo := tomaTestigos% "datos/P7-10-1.ped"
private theorem okpg10Y1 : pg10Y1.todas
    (Testigo.ver columnas pg10F.carta pg10T.inicio sinGiros) := by decide +kernel

private noncomputable def pg10Y2 : Coleccion Testigo := tomaTestigos% "datos/P7-10-2.ped"
private theorem okpg10Y2 : pg10Y2.todas
    (Testigo.ver columnas pg10F.carta pg10T.inicio sinGiros) := by decide +kernel

private noncomputable def pg10Y3 : Coleccion Testigo := tomaTestigos% "datos/P7-10-3.ped"
private theorem okpg10Y3 : pg10Y3.todas
    (Testigo.ver columnas pg10F.carta pg10T.inicio sinGiros) := by decide +kernel

private noncomputable def pg10Y4 : Coleccion Testigo := tomaTestigos% "datos/P7-10-4.ped"
private theorem okpg10Y4 : pg10Y4.todas
    (Testigo.ver columnas pg10F.carta pg10T.inicio sinGiros) := by decide +kernel

noncomputable def pg10Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg10Y0) (bancoP pg10Y1)) (Coleccion.rama (bancoP pg10Y2) (Coleccion.rama (bancoP pg10Y3) (bancoP pg10Y4))))

theorem pg10Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg10M A 10) :
    Acredita (Excepcion A columnas) pg10Banco := by
  have a := listapg10F.menu reglaspg10G (M:=A) h
  have u := prodpg10T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg10Y0) (aceptaP z a u (no_gira _) okpg10Y1)) (acreditar (aceptaP z a u (no_gira _) okpg10Y2) (acreditar (aceptaP z a u (no_gira _) okpg10Y3) (aceptaP z a u (no_gira _) okpg10Y4))))

#print axioms pg10Verificado

end Particion592.Nucleo.Caso7
