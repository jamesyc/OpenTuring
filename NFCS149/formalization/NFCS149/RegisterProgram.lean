module

public import OpenTuring.RegisterMachine.Basic
public import OpenTuring.Encoding.LookupTree

/-! A register program generated from the seven literal postfix rows and the
macro expansion checked by the controller certificate. The physical register order
is O,T,R,B,C,L,S,W. This definition makes no correctness assertion. -/

@[expose] public section
namespace NFCS149.RegisterProgram
set_option maxRecDepth 100000
open OpenTuring.RegisterMachine

abbrev Label := Fin 2177
abbrev Register := Fin 8

def originalLabels_rooteeeeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (0)) (.leaf (32031))) (.leaf (30942))) (.branch (.leaf (30398)) (.leaf (31487)))) (.branch (.branch (.leaf (30125)) (.leaf (31214))) (.branch (.leaf (30670)) (.leaf (31760))))) (.branch (.branch (.branch (.branch (.leaf (3002)) (.leaf (32168))) (.leaf (31078))) (.branch (.leaf (30533)) (.leaf (31623)))) (.branch (.branch (.leaf (30261)) (.leaf (31350))) (.branch (.leaf (30805)) (.leaf (31896)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1947)) (.leaf (32100))) (.leaf (31010))) (.branch (.leaf (30465)) (.leaf (31555)))) (.branch (.branch (.leaf (30193)) (.leaf (31282))) (.branch (.leaf (30738)) (.leaf (31827))))) (.branch (.branch (.branch (.leaf (30057)) (.leaf (31146))) (.branch (.leaf (30601)) (.leaf (31692)))) (.branch (.branch (.leaf (30329)) (.leaf (31418))) (.branch (.leaf (30874)) (.leaf (31963))))))

def originalLabels_rooteeeeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1912)) (.leaf (32066))) (.leaf (30975))) (.branch (.leaf (30431)) (.leaf (31521)))) (.branch (.branch (.leaf (30159)) (.leaf (31248))) (.branch (.leaf (30704)) (.leaf (31794))))) (.branch (.branch (.branch (.leaf (30023)) (.leaf (31112))) (.branch (.leaf (30567)) (.leaf (31657)))) (.branch (.branch (.leaf (30295)) (.leaf (31384))) (.branch (.leaf (30840)) (.leaf (31930)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2013)) (.leaf (32134))) (.leaf (31044))) (.branch (.leaf (30500)) (.leaf (31589)))) (.branch (.branch (.leaf (30227)) (.leaf (31316))) (.branch (.leaf (30771)) (.leaf (31861))))) (.branch (.branch (.branch (.leaf (30091)) (.leaf (31180))) (.branch (.leaf (30635)) (.leaf (31726)))) (.branch (.branch (.leaf (30363)) (.leaf (31452))) (.branch (.leaf (30907)) (.leaf (31998))))))

def originalLabels_rooteeeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeeeee) (originalLabels_rooteeeeeo)

def originalLabels_rooteeeeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (18)) (.leaf (32049))) (.leaf (30959))) (.branch (.leaf (30415)) (.leaf (31504)))) (.branch (.branch (.leaf (30142)) (.leaf (31231))) (.branch (.leaf (30686)) (.leaf (31777))))) (.branch (.branch (.branch (.leaf (30005)) (.leaf (31095))) (.branch (.leaf (30550)) (.leaf (31640)))) (.branch (.branch (.leaf (30278)) (.leaf (31367))) (.branch (.leaf (30823)) (.leaf (31913)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1984)) (.leaf (32117))) (.leaf (31027))) (.branch (.leaf (30482)) (.leaf (31572)))) (.branch (.branch (.leaf (30210)) (.leaf (31299))) (.branch (.leaf (30755)) (.leaf (31845))))) (.branch (.branch (.branch (.leaf (30074)) (.leaf (31163))) (.branch (.leaf (30618)) (.leaf (31709)))) (.branch (.branch (.leaf (30346)) (.leaf (31435))) (.branch (.leaf (30891)) (.leaf (31981))))))

def originalLabels_rooteeeeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1929)) (.leaf (32083))) (.leaf (30992))) (.branch (.leaf (30448)) (.leaf (31537)))) (.branch (.branch (.leaf (30176)) (.leaf (31265))) (.branch (.leaf (30720)) (.leaf (31811))))) (.branch (.branch (.branch (.leaf (30040)) (.leaf (31129))) (.branch (.leaf (30584)) (.leaf (31674)))) (.branch (.branch (.leaf (30312)) (.leaf (31401))) (.branch (.leaf (30856)) (.leaf (31947)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2030)) (.leaf (32151))) (.leaf (31061))) (.branch (.leaf (30517)) (.leaf (31605)))) (.branch (.branch (.leaf (30244)) (.leaf (31333))) (.branch (.leaf (30788)) (.leaf (31879))))) (.branch (.branch (.branch (.leaf (30108)) (.leaf (31197))) (.branch (.leaf (30652)) (.leaf (31742)))) (.branch (.branch (.leaf (30381)) (.leaf (31469))) (.branch (.leaf (30925)) (.leaf (32015))))))

def originalLabels_rooteeeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeeeoe) (originalLabels_rooteeeeoo)

def originalLabels_rooteeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeeee) (originalLabels_rooteeeeo)

def originalLabels_rooteeeoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (10)) (.leaf (32040))) (.leaf (30950))) (.branch (.leaf (30406)) (.leaf (31495)))) (.branch (.branch (.leaf (30133)) (.leaf (31223))) (.branch (.leaf (30678)) (.leaf (31768))))) (.branch (.branch (.branch (.leaf (10006)) (.leaf (31086))) (.branch (.leaf (30542)) (.leaf (31631)))) (.branch (.branch (.leaf (30270)) (.leaf (31359))) (.branch (.leaf (30814)) (.leaf (31904)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1976)) (.leaf (32109))) (.leaf (31018))) (.branch (.leaf (30474)) (.leaf (31563)))) (.branch (.branch (.leaf (30202)) (.leaf (31291))) (.branch (.leaf (30746)) (.leaf (31836))))) (.branch (.branch (.branch (.leaf (30065)) (.leaf (31155))) (.branch (.leaf (30610)) (.leaf (31700)))) (.branch (.branch (.leaf (30338)) (.leaf (31427))) (.branch (.leaf (30882)) (.leaf (31972))))))

def originalLabels_rooteeeoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1921)) (.leaf (32074))) (.leaf (30984))) (.branch (.leaf (30440)) (.leaf (31529)))) (.branch (.branch (.leaf (30168)) (.leaf (31256))) (.branch (.leaf (30712)) (.leaf (31802))))) (.branch (.branch (.branch (.leaf (30032)) (.leaf (31120))) (.branch (.leaf (30576)) (.leaf (31666)))) (.branch (.branch (.leaf (30304)) (.leaf (31393))) (.branch (.leaf (30848)) (.leaf (31938)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2022)) (.leaf (32142))) (.leaf (31052))) (.branch (.leaf (30508)) (.leaf (31597)))) (.branch (.branch (.leaf (30236)) (.leaf (31324))) (.branch (.leaf (30780)) (.leaf (31870))))) (.branch (.branch (.branch (.leaf (30099)) (.leaf (31188))) (.branch (.leaf (30644)) (.leaf (31734)))) (.branch (.branch (.leaf (30372)) (.leaf (31460))) (.branch (.leaf (30916)) (.leaf (32006))))))

def originalLabels_rooteeeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeeoee) (originalLabels_rooteeeoeo)

def originalLabels_rooteeeooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (26)) (.leaf (32057))) (.leaf (30967))) (.branch (.leaf (30423)) (.leaf (31512)))) (.branch (.branch (.leaf (30150)) (.leaf (31240))) (.branch (.leaf (30695)) (.leaf (31785))))) (.branch (.branch (.branch (.leaf (30014)) (.leaf (31103))) (.branch (.leaf (30559)) (.leaf (31649)))) (.branch (.branch (.leaf (30287)) (.leaf (31376))) (.branch (.leaf (30831)) (.leaf (31921)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2004)) (.leaf (32125))) (.leaf (31035))) (.branch (.leaf (30491)) (.leaf (31580)))) (.branch (.branch (.leaf (30219)) (.leaf (31308))) (.branch (.leaf (30763)) (.leaf (31853))))) (.branch (.branch (.branch (.leaf (30082)) (.leaf (31172))) (.branch (.leaf (30627)) (.leaf (31717)))) (.branch (.branch (.leaf (30354)) (.leaf (31444))) (.branch (.leaf (30899)) (.leaf (31989))))))

def originalLabels_rooteeeooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1937)) (.leaf (32091))) (.leaf (31001))) (.branch (.leaf (30457)) (.leaf (31546)))) (.branch (.branch (.leaf (30184)) (.leaf (31273))) (.branch (.leaf (30729)) (.leaf (31819))))) (.branch (.branch (.branch (.leaf (30048)) (.leaf (31138))) (.branch (.leaf (30593)) (.leaf (31683)))) (.branch (.branch (.leaf (30321)) (.leaf (31410))) (.branch (.leaf (30865)) (.leaf (31955)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2038)) (.leaf (32159))) (.leaf (31069))) (.branch (.leaf (30525)) (.leaf (31614)))) (.branch (.branch (.leaf (30253)) (.leaf (31342))) (.branch (.leaf (30797)) (.leaf (31887))))) (.branch (.branch (.branch (.leaf (30116)) (.leaf (31206))) (.branch (.leaf (30661)) (.leaf (31751)))) (.branch (.branch (.leaf (30389)) (.leaf (31478))) (.branch (.leaf (30933)) (.leaf (32023))))))

def originalLabels_rooteeeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeeooe) (originalLabels_rooteeeooo)

def originalLabels_rooteeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeeoe) (originalLabels_rooteeeoo)

def originalLabels_rooteee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeee) (originalLabels_rooteeeo)

def originalLabels_rooteeoeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (4)) (.leaf (32036))) (.leaf (30946))) (.branch (.leaf (30402)) (.leaf (31491)))) (.branch (.branch (.leaf (30129)) (.leaf (31219))) (.branch (.leaf (30674)) (.leaf (31764))))) (.branch (.branch (.branch (.leaf (10002)) (.leaf (31082))) (.branch (.leaf (30538)) (.leaf (31627)))) (.branch (.branch (.leaf (30265)) (.leaf (31355))) (.branch (.leaf (30810)) (.leaf (31900)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1952)) (.leaf (32104))) (.leaf (31014))) (.branch (.leaf (30469)) (.leaf (31559)))) (.branch (.branch (.leaf (30197)) (.leaf (31286))) (.branch (.leaf (30742)) (.leaf (31832))))) (.branch (.branch (.branch (.leaf (30061)) (.leaf (31151))) (.branch (.leaf (30606)) (.leaf (31696)))) (.branch (.branch (.leaf (30333)) (.leaf (31422))) (.branch (.leaf (30878)) (.leaf (31968))))))

def originalLabels_rooteeoeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1916)) (.leaf (32070))) (.leaf (30980))) (.branch (.leaf (30436)) (.leaf (31525)))) (.branch (.branch (.leaf (30163)) (.leaf (31252))) (.branch (.leaf (30708)) (.leaf (31798))))) (.branch (.branch (.branch (.leaf (30027)) (.leaf (31116))) (.branch (.leaf (30571)) (.leaf (31661)))) (.branch (.branch (.leaf (30299)) (.leaf (31389))) (.branch (.leaf (30844)) (.leaf (31934)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2017)) (.leaf (32138))) (.leaf (31048))) (.branch (.leaf (30504)) (.leaf (31593)))) (.branch (.branch (.leaf (30231)) (.leaf (31320))) (.branch (.leaf (30776)) (.leaf (31866))))) (.branch (.branch (.branch (.leaf (30095)) (.leaf (31184))) (.branch (.leaf (30639)) (.leaf (31730)))) (.branch (.branch (.leaf (30367)) (.leaf (31456))) (.branch (.leaf (30912)) (.leaf (32002))))))

def originalLabels_rooteeoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeoeee) (originalLabels_rooteeoeeo)

def originalLabels_rooteeoeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (22)) (.leaf (32053))) (.leaf (30963))) (.branch (.leaf (30419)) (.leaf (31508)))) (.branch (.branch (.leaf (30146)) (.leaf (31235))) (.branch (.leaf (30691)) (.leaf (31781))))) (.branch (.branch (.branch (.leaf (30010)) (.leaf (31099))) (.branch (.leaf (30554)) (.leaf (31644)))) (.branch (.branch (.leaf (30283)) (.leaf (31371))) (.branch (.leaf (30827)) (.leaf (31917)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2000)) (.leaf (32121))) (.leaf (31031))) (.branch (.leaf (30487)) (.leaf (31576)))) (.branch (.branch (.leaf (30215)) (.leaf (31304))) (.branch (.leaf (30759)) (.leaf (31849))))) (.branch (.branch (.branch (.leaf (30078)) (.leaf (31167))) (.branch (.leaf (30622)) (.leaf (31713)))) (.branch (.branch (.leaf (30350)) (.leaf (31439))) (.branch (.leaf (30895)) (.leaf (31985))))))

def originalLabels_rooteeoeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1933)) (.leaf (32087))) (.leaf (30997))) (.branch (.leaf (30453)) (.leaf (31542)))) (.branch (.branch (.leaf (30180)) (.leaf (31269))) (.branch (.leaf (30725)) (.leaf (31815))))) (.branch (.branch (.branch (.leaf (30044)) (.leaf (31133))) (.branch (.leaf (30589)) (.leaf (31679)))) (.branch (.branch (.leaf (30317)) (.leaf (31406))) (.branch (.leaf (30861)) (.leaf (31951)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2034)) (.leaf (32155))) (.leaf (31065))) (.branch (.leaf (30521)) (.leaf (31610)))) (.branch (.branch (.leaf (30249)) (.leaf (31338))) (.branch (.leaf (30793)) (.leaf (31883))))) (.branch (.branch (.branch (.leaf (30112)) (.leaf (31202))) (.branch (.leaf (30657)) (.leaf (31747)))) (.branch (.branch (.leaf (30385)) (.leaf (31473))) (.branch (.leaf (30929)) (.leaf (32019))))))

def originalLabels_rooteeoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeoeoe) (originalLabels_rooteeoeoo)

def originalLabels_rooteeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeoee) (originalLabels_rooteeoeo)

def originalLabels_rooteeooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (14)) (.leaf (32045))) (.leaf (30954))) (.branch (.leaf (30410)) (.leaf (31499)))) (.branch (.branch (.leaf (30137)) (.leaf (31227))) (.branch (.leaf (30682)) (.leaf (31772))))) (.branch (.branch (.branch (.leaf (30001)) (.leaf (31091))) (.branch (.leaf (30546)) (.leaf (31636)))) (.branch (.branch (.leaf (30274)) (.leaf (31363))) (.branch (.leaf (30818)) (.leaf (31908)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1980)) (.leaf (32113))) (.leaf (31023))) (.branch (.leaf (30478)) (.leaf (31567)))) (.branch (.branch (.leaf (30206)) (.leaf (31295))) (.branch (.leaf (30751)) (.leaf (31841))))) (.branch (.branch (.branch (.leaf (30069)) (.leaf (31159))) (.branch (.leaf (30614)) (.leaf (31704)))) (.branch (.branch (.leaf (30342)) (.leaf (31431))) (.branch (.leaf (30887)) (.leaf (31977))))))

def originalLabels_rooteeooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1925)) (.leaf (32078))) (.leaf (30988))) (.branch (.leaf (30444)) (.leaf (31533)))) (.branch (.branch (.leaf (30172)) (.leaf (31261))) (.branch (.leaf (30716)) (.leaf (31806))))) (.branch (.branch (.branch (.leaf (30036)) (.leaf (31125))) (.branch (.leaf (30580)) (.leaf (31670)))) (.branch (.branch (.leaf (30308)) (.leaf (31397))) (.branch (.leaf (30852)) (.leaf (31942)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2026)) (.leaf (32146))) (.leaf (31057))) (.branch (.leaf (30512)) (.leaf (31601)))) (.branch (.branch (.leaf (30240)) (.leaf (31329))) (.branch (.leaf (30784)) (.leaf (31875))))) (.branch (.branch (.branch (.leaf (30103)) (.leaf (31193))) (.branch (.leaf (30648)) (.leaf (31738)))) (.branch (.branch (.leaf (30376)) (.leaf (31465))) (.branch (.leaf (30921)) (.leaf (32010))))))

def originalLabels_rooteeooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeooee) (originalLabels_rooteeooeo)

def originalLabels_rooteeoooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1800)) (.leaf (32062))) (.leaf (30971))) (.branch (.leaf (30427)) (.leaf (31516)))) (.branch (.branch (.leaf (30155)) (.leaf (31244))) (.branch (.leaf (30699)) (.leaf (31789))))) (.branch (.branch (.branch (.leaf (30018)) (.leaf (31107))) (.branch (.leaf (30563)) (.leaf (31653)))) (.branch (.branch (.leaf (30291)) (.leaf (31380))) (.branch (.leaf (30835)) (.leaf (31925)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2009)) (.leaf (32130))) (.leaf (31039))) (.branch (.leaf (30495)) (.leaf (31584)))) (.branch (.branch (.leaf (30223)) (.leaf (31312))) (.branch (.leaf (30767)) (.leaf (31857))))) (.branch (.branch (.branch (.leaf (30087)) (.leaf (31176))) (.branch (.leaf (30631)) (.leaf (31722)))) (.branch (.branch (.leaf (30359)) (.leaf (31448))) (.branch (.leaf (30903)) (.leaf (31994))))))

def originalLabels_rooteeoooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1942)) (.leaf (32096))) (.leaf (31005))) (.branch (.leaf (30461)) (.leaf (31550)))) (.branch (.branch (.leaf (30188)) (.leaf (31278))) (.branch (.leaf (30733)) (.leaf (31823))))) (.branch (.branch (.branch (.leaf (30053)) (.leaf (31142))) (.branch (.leaf (30597)) (.leaf (31687)))) (.branch (.branch (.leaf (30325)) (.leaf (31414))) (.branch (.leaf (30869)) (.leaf (31959)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2043)) (.leaf (32163))) (.leaf (31073))) (.branch (.leaf (30529)) (.leaf (31618)))) (.branch (.branch (.leaf (30257)) (.leaf (31346))) (.branch (.leaf (30801)) (.leaf (31892))))) (.branch (.branch (.branch (.leaf (30121)) (.leaf (31210))) (.branch (.leaf (30666)) (.leaf (31755)))) (.branch (.branch (.leaf (30393)) (.leaf (31482))) (.branch (.leaf (30938)) (.leaf (32027))))))

def originalLabels_rooteeooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeoooe) (originalLabels_rooteeoooo)

def originalLabels_rooteeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeooe) (originalLabels_rooteeooo)

def originalLabels_rooteeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteeoe) (originalLabels_rooteeoo)

def originalLabels_rootee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteee) (originalLabels_rooteeo)

def originalLabels_rooteoeeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (2)) (.leaf (32034))) (.leaf (30944))) (.branch (.leaf (30400)) (.leaf (31489)))) (.branch (.branch (.leaf (30127)) (.leaf (31216))) (.branch (.leaf (30672)) (.leaf (31762))))) (.branch (.branch (.branch (.leaf (4000)) (.leaf (31080))) (.branch (.leaf (30535)) (.leaf (31625)))) (.branch (.branch (.leaf (30263)) (.leaf (31352))) (.branch (.leaf (30807)) (.leaf (31898)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1949)) (.leaf (32102))) (.leaf (31012))) (.branch (.leaf (30467)) (.leaf (31557)))) (.branch (.branch (.leaf (30195)) (.leaf (31284))) (.branch (.leaf (30740)) (.leaf (31830))))) (.branch (.branch (.branch (.leaf (30059)) (.leaf (31149))) (.branch (.leaf (30604)) (.leaf (31694)))) (.branch (.branch (.leaf (30331)) (.leaf (31420))) (.branch (.leaf (30876)) (.leaf (31966))))))

def originalLabels_rooteoeeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1914)) (.leaf (32068))) (.leaf (30978))) (.branch (.leaf (30434)) (.leaf (31523)))) (.branch (.branch (.leaf (30161)) (.leaf (31250))) (.branch (.leaf (30706)) (.leaf (31796))))) (.branch (.branch (.branch (.leaf (30025)) (.leaf (31114))) (.branch (.leaf (30569)) (.leaf (31659)))) (.branch (.branch (.leaf (30297)) (.leaf (31386))) (.branch (.leaf (30842)) (.leaf (31932)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2015)) (.leaf (32136))) (.leaf (31046))) (.branch (.leaf (30502)) (.leaf (31591)))) (.branch (.branch (.leaf (30229)) (.leaf (31318))) (.branch (.leaf (30774)) (.leaf (31864))))) (.branch (.branch (.branch (.leaf (30093)) (.leaf (31182))) (.branch (.leaf (30637)) (.leaf (31728)))) (.branch (.branch (.leaf (30365)) (.leaf (31454))) (.branch (.leaf (30910)) (.leaf (32000))))))

def originalLabels_rooteoeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteoeeee) (originalLabels_rooteoeeeo)

def originalLabels_rooteoeeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (20)) (.leaf (32051))) (.leaf (30961))) (.branch (.leaf (30417)) (.leaf (31506)))) (.branch (.branch (.leaf (30144)) (.leaf (31233))) (.branch (.leaf (30689)) (.leaf (31779))))) (.branch (.branch (.branch (.leaf (30007)) (.leaf (31097))) (.branch (.leaf (30552)) (.leaf (31642)))) (.branch (.branch (.leaf (30280)) (.leaf (31369))) (.branch (.leaf (30825)) (.leaf (31915)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1986)) (.leaf (32119))) (.leaf (31029))) (.branch (.leaf (30485)) (.leaf (31574)))) (.branch (.branch (.leaf (30213)) (.leaf (31301))) (.branch (.leaf (30757)) (.leaf (31847))))) (.branch (.branch (.branch (.leaf (30076)) (.leaf (31165))) (.branch (.leaf (30620)) (.leaf (31711)))) (.branch (.branch (.leaf (30348)) (.leaf (31437))) (.branch (.leaf (30893)) (.leaf (31983))))))

def originalLabels_rooteoeeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1931)) (.leaf (32085))) (.leaf (30995))) (.branch (.leaf (30450)) (.leaf (31539)))) (.branch (.branch (.leaf (30178)) (.leaf (31267))) (.branch (.leaf (30723)) (.leaf (31813))))) (.branch (.branch (.branch (.leaf (30042)) (.leaf (31131))) (.branch (.leaf (30587)) (.leaf (31676)))) (.branch (.branch (.leaf (30314)) (.leaf (31404))) (.branch (.leaf (30859)) (.leaf (31949)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2032)) (.leaf (32153))) (.leaf (31063))) (.branch (.leaf (30519)) (.leaf (31608)))) (.branch (.branch (.leaf (30246)) (.leaf (31335))) (.branch (.leaf (30791)) (.leaf (31881))))) (.branch (.branch (.branch (.leaf (30110)) (.leaf (31199))) (.branch (.leaf (30655)) (.leaf (31745)))) (.branch (.branch (.leaf (30383)) (.leaf (31471))) (.branch (.leaf (30927)) (.leaf (32017))))))

def originalLabels_rooteoeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteoeeoe) (originalLabels_rooteoeeoo)

def originalLabels_rooteoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteoeee) (originalLabels_rooteoeeo)

def originalLabels_rooteoeoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (12)) (.leaf (32042))) (.leaf (30952))) (.branch (.leaf (30408)) (.leaf (31497)))) (.branch (.branch (.leaf (30135)) (.leaf (31225))) (.branch (.leaf (30680)) (.leaf (31770))))) (.branch (.branch (.branch (.leaf (10009)) (.leaf (31089))) (.branch (.leaf (30544)) (.leaf (31633)))) (.branch (.branch (.leaf (30272)) (.leaf (31361))) (.branch (.leaf (30816)) (.leaf (31906)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1978)) (.leaf (32111))) (.leaf (31021))) (.branch (.leaf (30476)) (.leaf (31565)))) (.branch (.branch (.leaf (30204)) (.leaf (31293))) (.branch (.leaf (30748)) (.leaf (31838))))) (.branch (.branch (.branch (.leaf (30067)) (.leaf (31157))) (.branch (.leaf (30612)) (.leaf (31702)))) (.branch (.branch (.leaf (30340)) (.leaf (31429))) (.branch (.leaf (30884)) (.leaf (31974))))))

def originalLabels_rooteoeoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1923)) (.leaf (32076))) (.leaf (30986))) (.branch (.leaf (30442)) (.leaf (31531)))) (.branch (.branch (.leaf (30170)) (.leaf (31259))) (.branch (.leaf (30714)) (.leaf (31804))))) (.branch (.branch (.branch (.leaf (30034)) (.leaf (31123))) (.branch (.leaf (30578)) (.leaf (31668)))) (.branch (.branch (.leaf (30306)) (.leaf (31395))) (.branch (.leaf (30850)) (.leaf (31940)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2024)) (.leaf (32144))) (.leaf (31055))) (.branch (.leaf (30510)) (.leaf (31599)))) (.branch (.branch (.leaf (30238)) (.leaf (31327))) (.branch (.leaf (30782)) (.leaf (31872))))) (.branch (.branch (.branch (.leaf (30101)) (.leaf (31191))) (.branch (.leaf (30646)) (.leaf (31736)))) (.branch (.branch (.leaf (30374)) (.leaf (31463))) (.branch (.leaf (30918)) (.leaf (32008))))))

def originalLabels_rooteoeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteoeoee) (originalLabels_rooteoeoeo)

def originalLabels_rooteoeooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (28)) (.leaf (32059))) (.leaf (30969))) (.branch (.leaf (30425)) (.leaf (31514)))) (.branch (.branch (.leaf (30153)) (.leaf (31242))) (.branch (.leaf (30697)) (.leaf (31787))))) (.branch (.branch (.branch (.leaf (30016)) (.leaf (31105))) (.branch (.leaf (30561)) (.leaf (31651)))) (.branch (.branch (.leaf (30289)) (.leaf (31378))) (.branch (.leaf (30833)) (.leaf (31923)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2006)) (.leaf (32127))) (.leaf (31037))) (.branch (.leaf (30493)) (.leaf (31582)))) (.branch (.branch (.leaf (30221)) (.leaf (31310))) (.branch (.leaf (30765)) (.leaf (31855))))) (.branch (.branch (.branch (.leaf (30085)) (.leaf (31174))) (.branch (.leaf (30629)) (.leaf (31719)))) (.branch (.branch (.leaf (30357)) (.leaf (31446))) (.branch (.leaf (30901)) (.leaf (31991))))))

def originalLabels_rooteoeooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1940)) (.leaf (32093))) (.leaf (31003))) (.branch (.leaf (30459)) (.leaf (31548)))) (.branch (.branch (.leaf (30186)) (.leaf (31276))) (.branch (.leaf (30731)) (.leaf (31821))))) (.branch (.branch (.branch (.leaf (30050)) (.leaf (31140))) (.branch (.leaf (30595)) (.leaf (31685)))) (.branch (.branch (.leaf (30323)) (.leaf (31412))) (.branch (.leaf (30867)) (.leaf (31957)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2040)) (.leaf (32161))) (.leaf (31071))) (.branch (.leaf (30527)) (.leaf (31616)))) (.branch (.branch (.leaf (30255)) (.leaf (31344))) (.branch (.leaf (30799)) (.leaf (31889))))) (.branch (.branch (.branch (.leaf (30119)) (.leaf (31208))) (.branch (.leaf (30663)) (.leaf (31753)))) (.branch (.branch (.leaf (30391)) (.leaf (31480))) (.branch (.leaf (30935)) (.leaf (32025))))))

def originalLabels_rooteoeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteoeooe) (originalLabels_rooteoeooo)

def originalLabels_rooteoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteoeoe) (originalLabels_rooteoeoo)

def originalLabels_rooteoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteoee) (originalLabels_rooteoeo)

def originalLabels_rooteooeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (8)) (.leaf (32038))) (.leaf (30948))) (.branch (.leaf (30404)) (.leaf (31493)))) (.branch (.branch (.leaf (30131)) (.leaf (31221))) (.branch (.leaf (30676)) (.leaf (31766))))) (.branch (.branch (.branch (.leaf (10004)) (.leaf (31084))) (.branch (.leaf (30540)) (.leaf (31629)))) (.branch (.branch (.leaf (30267)) (.leaf (31357))) (.branch (.leaf (30812)) (.leaf (31902)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1972)) (.leaf (32107))) (.leaf (31016))) (.branch (.leaf (30472)) (.leaf (31561)))) (.branch (.branch (.leaf (30199)) (.leaf (31289))) (.branch (.leaf (30744)) (.leaf (31834))))) (.branch (.branch (.branch (.leaf (30063)) (.leaf (31153))) (.branch (.leaf (30608)) (.leaf (31698)))) (.branch (.branch (.leaf (30335)) (.leaf (31424))) (.branch (.leaf (30880)) (.leaf (31970))))))

def originalLabels_rooteooeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1919)) (.leaf (32072))) (.leaf (30982))) (.branch (.leaf (30438)) (.leaf (31527)))) (.branch (.branch (.leaf (30165)) (.leaf (31254))) (.branch (.leaf (30710)) (.leaf (31800))))) (.branch (.branch (.branch (.leaf (30029)) (.leaf (31118))) (.branch (.leaf (30573)) (.leaf (31664)))) (.branch (.branch (.leaf (30301)) (.leaf (31391))) (.branch (.leaf (30846)) (.leaf (31936)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2020)) (.leaf (32140))) (.leaf (31050))) (.branch (.leaf (30506)) (.leaf (31595)))) (.branch (.branch (.leaf (30233)) (.leaf (31322))) (.branch (.leaf (30778)) (.leaf (31868))))) (.branch (.branch (.branch (.leaf (30097)) (.leaf (31186))) (.branch (.leaf (30641)) (.leaf (31732)))) (.branch (.branch (.leaf (30370)) (.leaf (31458))) (.branch (.leaf (30914)) (.leaf (32004))))))

def originalLabels_rooteooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteooeee) (originalLabels_rooteooeeo)

def originalLabels_rooteooeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (24)) (.leaf (32055))) (.leaf (30965))) (.branch (.leaf (30421)) (.leaf (31510)))) (.branch (.branch (.leaf (30148)) (.leaf (31237))) (.branch (.leaf (30693)) (.leaf (31783))))) (.branch (.branch (.branch (.leaf (30012)) (.leaf (31101))) (.branch (.leaf (30557)) (.leaf (31647)))) (.branch (.branch (.leaf (30285)) (.leaf (31373))) (.branch (.leaf (30829)) (.leaf (31919)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2002)) (.leaf (32123))) (.leaf (31033))) (.branch (.leaf (30489)) (.leaf (31578)))) (.branch (.branch (.leaf (30217)) (.leaf (31306))) (.branch (.leaf (30761)) (.leaf (31851))))) (.branch (.branch (.branch (.leaf (30080)) (.leaf (31169))) (.branch (.leaf (30625)) (.leaf (31715)))) (.branch (.branch (.leaf (30352)) (.leaf (31441))) (.branch (.leaf (30897)) (.leaf (31987))))))

def originalLabels_rooteooeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1935)) (.leaf (32089))) (.leaf (30999))) (.branch (.leaf (30455)) (.leaf (31544)))) (.branch (.branch (.leaf (30182)) (.leaf (31271))) (.branch (.leaf (30727)) (.leaf (31817))))) (.branch (.branch (.branch (.leaf (30046)) (.leaf (31135))) (.branch (.leaf (30591)) (.leaf (31681)))) (.branch (.branch (.leaf (30319)) (.leaf (31408))) (.branch (.leaf (30863)) (.leaf (31953)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2036)) (.leaf (32157))) (.leaf (31067))) (.branch (.leaf (30523)) (.leaf (31612)))) (.branch (.branch (.leaf (30251)) (.leaf (31340))) (.branch (.leaf (30795)) (.leaf (31885))))) (.branch (.branch (.branch (.leaf (30114)) (.leaf (31204))) (.branch (.leaf (30659)) (.leaf (31749)))) (.branch (.branch (.leaf (30387)) (.leaf (31476))) (.branch (.leaf (30931)) (.leaf (32021))))))

def originalLabels_rooteooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteooeoe) (originalLabels_rooteooeoo)

def originalLabels_rooteooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteooee) (originalLabels_rooteooeo)

def originalLabels_rooteoooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (16)) (.leaf (32047))) (.leaf (30956))) (.branch (.leaf (30413)) (.leaf (31501)))) (.branch (.branch (.leaf (30140)) (.leaf (31229))) (.branch (.leaf (30684)) (.leaf (31775))))) (.branch (.branch (.branch (.leaf (30003)) (.leaf (31093))) (.branch (.leaf (30548)) (.leaf (31638)))) (.branch (.branch (.leaf (30276)) (.leaf (31365))) (.branch (.leaf (30821)) (.leaf (31911)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1982)) (.leaf (32115))) (.leaf (31025))) (.branch (.leaf (30480)) (.leaf (31569)))) (.branch (.branch (.leaf (30208)) (.leaf (31297))) (.branch (.leaf (30753)) (.leaf (31843))))) (.branch (.branch (.branch (.leaf (30072)) (.leaf (31161))) (.branch (.leaf (30616)) (.leaf (31707)))) (.branch (.branch (.leaf (30344)) (.leaf (31433))) (.branch (.leaf (30889)) (.leaf (31979))))))

def originalLabels_rooteoooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1927)) (.leaf (32080))) (.leaf (30990))) (.branch (.leaf (30446)) (.leaf (31535)))) (.branch (.branch (.leaf (30174)) (.leaf (31263))) (.branch (.leaf (30718)) (.leaf (31808))))) (.branch (.branch (.branch (.leaf (30038)) (.leaf (31127))) (.branch (.leaf (30582)) (.leaf (31672)))) (.branch (.branch (.leaf (30310)) (.leaf (31399))) (.branch (.leaf (30854)) (.leaf (31944)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2028)) (.leaf (32149))) (.leaf (31059))) (.branch (.leaf (30514)) (.leaf (31603)))) (.branch (.branch (.leaf (30242)) (.leaf (31331))) (.branch (.leaf (30786)) (.leaf (31877))))) (.branch (.branch (.branch (.leaf (30106)) (.leaf (31195))) (.branch (.leaf (30650)) (.leaf (31740)))) (.branch (.branch (.leaf (30378)) (.leaf (31467))) (.branch (.leaf (30923)) (.leaf (32012))))))

def originalLabels_rooteoooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteoooee) (originalLabels_rooteoooeo)

def originalLabels_rooteooooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1910)) (.leaf (32064))) (.leaf (30973))) (.branch (.leaf (30429)) (.leaf (31519)))) (.branch (.branch (.leaf (30157)) (.leaf (31246))) (.branch (.leaf (30702)) (.leaf (31792))))) (.branch (.branch (.branch (.leaf (30021)) (.leaf (31110))) (.branch (.leaf (30565)) (.leaf (31655)))) (.branch (.branch (.leaf (30293)) (.leaf (31382))) (.branch (.leaf (30838)) (.leaf (31928)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2011)) (.leaf (32132))) (.leaf (31042))) (.branch (.leaf (30497)) (.leaf (31586)))) (.branch (.branch (.leaf (30225)) (.leaf (31314))) (.branch (.leaf (30769)) (.leaf (31859))))) (.branch (.branch (.branch (.leaf (30089)) (.leaf (31178))) (.branch (.leaf (30633)) (.leaf (31724)))) (.branch (.branch (.leaf (30361)) (.leaf (31450))) (.branch (.leaf (30905)) (.leaf (31996))))))

def originalLabels_rooteooooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1944)) (.leaf (32098))) (.leaf (31008))) (.branch (.leaf (30463)) (.leaf (31552)))) (.branch (.branch (.leaf (30191)) (.leaf (31280))) (.branch (.leaf (30736)) (.leaf (31825))))) (.branch (.branch (.branch (.leaf (30055)) (.leaf (31144))) (.branch (.leaf (30599)) (.leaf (31690)))) (.branch (.branch (.leaf (30327)) (.leaf (31416))) (.branch (.leaf (30872)) (.leaf (31961)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2045)) (.leaf (32166))) (.leaf (31076))) (.branch (.leaf (30531)) (.leaf (31621)))) (.branch (.branch (.leaf (30259)) (.leaf (31348))) (.branch (.leaf (30803)) (.leaf (31894))))) (.branch (.branch (.branch (.leaf (30123)) (.leaf (31212))) (.branch (.leaf (30668)) (.leaf (31758)))) (.branch (.branch (.leaf (30396)) (.leaf (31484))) (.branch (.leaf (30940)) (.leaf (32029))))))

def originalLabels_rooteoooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteooooe) (originalLabels_rooteooooo)

def originalLabels_rooteooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteoooe) (originalLabels_rooteoooo)

def originalLabels_rooteoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteooe) (originalLabels_rooteooo)

def originalLabels_rooteo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rooteoe) (originalLabels_rooteoo)

def originalLabels_roote : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootee) (originalLabels_rooteo)

def originalLabels_rootoeeeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1)) (.leaf (32033))) (.leaf (30943))) (.branch (.leaf (30399)) (.leaf (31488)))) (.branch (.branch (.leaf (30126)) (.leaf (31215))) (.branch (.leaf (30671)) (.leaf (31761))))) (.branch (.branch (.branch (.leaf (3003)) (.leaf (31079))) (.branch (.leaf (30534)) (.leaf (31624)))) (.branch (.branch (.leaf (30262)) (.leaf (31351))) (.branch (.leaf (30806)) (.leaf (31897)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1948)) (.leaf (32101))) (.leaf (31011))) (.branch (.leaf (30466)) (.leaf (31556)))) (.branch (.branch (.leaf (30194)) (.leaf (31283))) (.branch (.leaf (30739)) (.leaf (31829))))) (.branch (.branch (.branch (.leaf (30058)) (.leaf (31147))) (.branch (.leaf (30603)) (.leaf (31693)))) (.branch (.branch (.leaf (30330)) (.leaf (31419))) (.branch (.leaf (30875)) (.leaf (31965))))))

def originalLabels_rootoeeeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1913)) (.leaf (32067))) (.leaf (30977))) (.branch (.leaf (30432)) (.leaf (31522)))) (.branch (.branch (.leaf (30160)) (.leaf (31249))) (.branch (.leaf (30705)) (.leaf (31795))))) (.branch (.branch (.branch (.leaf (30024)) (.leaf (31113))) (.branch (.leaf (30568)) (.leaf (31658)))) (.branch (.branch (.leaf (30296)) (.leaf (31385))) (.branch (.leaf (30841)) (.leaf (31931)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2014)) (.leaf (32135))) (.leaf (31045))) (.branch (.leaf (30501)) (.leaf (31590)))) (.branch (.branch (.leaf (30228)) (.leaf (31317))) (.branch (.leaf (30773)) (.leaf (31863))))) (.branch (.branch (.branch (.leaf (30092)) (.leaf (31181))) (.branch (.leaf (30636)) (.leaf (31727)))) (.branch (.branch (.leaf (30364)) (.leaf (31453))) (.branch (.leaf (30909)) (.leaf (31999))))))

def originalLabels_rootoeeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeeeee) (originalLabels_rootoeeeeo)

def originalLabels_rootoeeeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (19)) (.leaf (32050))) (.leaf (30960))) (.branch (.leaf (30416)) (.leaf (31505)))) (.branch (.branch (.leaf (30143)) (.leaf (31232))) (.branch (.leaf (30688)) (.leaf (31778))))) (.branch (.branch (.branch (.leaf (30006)) (.leaf (31096))) (.branch (.leaf (30551)) (.leaf (31641)))) (.branch (.branch (.leaf (30279)) (.leaf (31368))) (.branch (.leaf (30824)) (.leaf (31914)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1985)) (.leaf (32118))) (.leaf (31028))) (.branch (.leaf (30484)) (.leaf (31573)))) (.branch (.branch (.leaf (30211)) (.leaf (31300))) (.branch (.leaf (30756)) (.leaf (31846))))) (.branch (.branch (.branch (.leaf (30075)) (.leaf (31164))) (.branch (.leaf (30619)) (.leaf (31710)))) (.branch (.branch (.leaf (30347)) (.leaf (31436))) (.branch (.leaf (30892)) (.leaf (31982))))))

def originalLabels_rootoeeeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1930)) (.leaf (32084))) (.leaf (30993))) (.branch (.leaf (30449)) (.leaf (31538)))) (.branch (.branch (.leaf (30177)) (.leaf (31266))) (.branch (.leaf (30721)) (.leaf (31812))))) (.branch (.branch (.branch (.leaf (30041)) (.leaf (31130))) (.branch (.leaf (30585)) (.leaf (31675)))) (.branch (.branch (.leaf (30313)) (.leaf (31402))) (.branch (.leaf (30857)) (.leaf (31948)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2031)) (.leaf (32152))) (.leaf (31062))) (.branch (.leaf (30518)) (.leaf (31607)))) (.branch (.branch (.leaf (30245)) (.leaf (31334))) (.branch (.leaf (30789)) (.leaf (31880))))) (.branch (.branch (.branch (.leaf (30109)) (.leaf (31198))) (.branch (.leaf (30653)) (.leaf (31744)))) (.branch (.branch (.leaf (30382)) (.leaf (31470))) (.branch (.leaf (30926)) (.leaf (32016))))))

def originalLabels_rootoeeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeeeoe) (originalLabels_rootoeeeoo)

def originalLabels_rootoeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeeee) (originalLabels_rootoeeeo)

def originalLabels_rootoeeoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (11)) (.leaf (32041))) (.leaf (30951))) (.branch (.leaf (30407)) (.leaf (31496)))) (.branch (.branch (.leaf (30134)) (.leaf (31224))) (.branch (.leaf (30679)) (.leaf (31769))))) (.branch (.branch (.branch (.leaf (10008)) (.leaf (31088))) (.branch (.leaf (30543)) (.leaf (31632)))) (.branch (.branch (.leaf (30271)) (.leaf (31360))) (.branch (.leaf (30815)) (.leaf (31905)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1977)) (.leaf (32110))) (.leaf (31020))) (.branch (.leaf (30475)) (.leaf (31564)))) (.branch (.branch (.leaf (30203)) (.leaf (31292))) (.branch (.leaf (30747)) (.leaf (31837))))) (.branch (.branch (.branch (.leaf (30066)) (.leaf (31156))) (.branch (.leaf (30611)) (.leaf (31701)))) (.branch (.branch (.leaf (30339)) (.leaf (31428))) (.branch (.leaf (30883)) (.leaf (31973))))))

def originalLabels_rootoeeoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1922)) (.leaf (32075))) (.leaf (30985))) (.branch (.leaf (30441)) (.leaf (31530)))) (.branch (.branch (.leaf (30169)) (.leaf (31258))) (.branch (.leaf (30713)) (.leaf (31803))))) (.branch (.branch (.branch (.leaf (30033)) (.leaf (31122))) (.branch (.leaf (30577)) (.leaf (31667)))) (.branch (.branch (.leaf (30305)) (.leaf (31394))) (.branch (.leaf (30849)) (.leaf (31939)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2023)) (.leaf (32143))) (.leaf (31054))) (.branch (.leaf (30509)) (.leaf (31598)))) (.branch (.branch (.leaf (30237)) (.leaf (31326))) (.branch (.leaf (30781)) (.leaf (31871))))) (.branch (.branch (.branch (.leaf (30100)) (.leaf (31190))) (.branch (.leaf (30645)) (.leaf (31735)))) (.branch (.branch (.leaf (30373)) (.leaf (31461))) (.branch (.leaf (30917)) (.leaf (32007))))))

def originalLabels_rootoeeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeeoee) (originalLabels_rootoeeoeo)

def originalLabels_rootoeeooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (27)) (.leaf (32058))) (.leaf (30968))) (.branch (.leaf (30424)) (.leaf (31513)))) (.branch (.branch (.leaf (30152)) (.leaf (31241))) (.branch (.leaf (30696)) (.leaf (31786))))) (.branch (.branch (.branch (.leaf (30015)) (.leaf (31104))) (.branch (.leaf (30560)) (.leaf (31650)))) (.branch (.branch (.leaf (30288)) (.leaf (31377))) (.branch (.leaf (30832)) (.leaf (31922)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2005)) (.leaf (32126))) (.leaf (31036))) (.branch (.leaf (30492)) (.leaf (31581)))) (.branch (.branch (.leaf (30220)) (.leaf (31309))) (.branch (.leaf (30764)) (.leaf (31854))))) (.branch (.branch (.branch (.leaf (30084)) (.leaf (31173))) (.branch (.leaf (30628)) (.leaf (31718)))) (.branch (.branch (.leaf (30356)) (.leaf (31445))) (.branch (.leaf (30900)) (.leaf (31990))))))

def originalLabels_rootoeeooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1938)) (.leaf (32092))) (.leaf (31002))) (.branch (.leaf (30458)) (.leaf (31547)))) (.branch (.branch (.leaf (30185)) (.leaf (31274))) (.branch (.leaf (30730)) (.leaf (31820))))) (.branch (.branch (.branch (.leaf (30049)) (.leaf (31139))) (.branch (.leaf (30594)) (.leaf (31684)))) (.branch (.branch (.leaf (30322)) (.leaf (31411))) (.branch (.leaf (30866)) (.leaf (31956)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2039)) (.leaf (32160))) (.leaf (31070))) (.branch (.leaf (30526)) (.leaf (31615)))) (.branch (.branch (.leaf (30254)) (.leaf (31343))) (.branch (.leaf (30798)) (.leaf (31888))))) (.branch (.branch (.branch (.leaf (30118)) (.leaf (31207))) (.branch (.leaf (30662)) (.leaf (31752)))) (.branch (.branch (.leaf (30390)) (.leaf (31479))) (.branch (.leaf (30934)) (.leaf (32024))))))

def originalLabels_rootoeeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeeooe) (originalLabels_rootoeeooo)

def originalLabels_rootoeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeeoe) (originalLabels_rootoeeoo)

def originalLabels_rootoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeee) (originalLabels_rootoeeo)

def originalLabels_rootoeoeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (5)) (.leaf (32037))) (.leaf (30947))) (.branch (.leaf (30403)) (.leaf (31492)))) (.branch (.branch (.leaf (30130)) (.leaf (31220))) (.branch (.leaf (30675)) (.leaf (31765))))) (.branch (.branch (.branch (.leaf (10003)) (.leaf (31083))) (.branch (.leaf (30539)) (.leaf (31628)))) (.branch (.branch (.leaf (30266)) (.leaf (31356))) (.branch (.leaf (30811)) (.leaf (31901)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1971)) (.leaf (32105))) (.leaf (31015))) (.branch (.leaf (30471)) (.leaf (31560)))) (.branch (.branch (.leaf (30198)) (.leaf (31288))) (.branch (.leaf (30743)) (.leaf (31833))))) (.branch (.branch (.branch (.leaf (30062)) (.leaf (31152))) (.branch (.leaf (30607)) (.leaf (31697)))) (.branch (.branch (.leaf (30334)) (.leaf (31423))) (.branch (.leaf (30879)) (.leaf (31969))))))

def originalLabels_rootoeoeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1918)) (.leaf (32071))) (.leaf (30981))) (.branch (.leaf (30437)) (.leaf (31526)))) (.branch (.branch (.leaf (30164)) (.leaf (31253))) (.branch (.leaf (30709)) (.leaf (31799))))) (.branch (.branch (.branch (.leaf (30028)) (.leaf (31117))) (.branch (.leaf (30572)) (.leaf (31663)))) (.branch (.branch (.leaf (30300)) (.leaf (31390))) (.branch (.leaf (30845)) (.leaf (31935)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2018)) (.leaf (32139))) (.leaf (31049))) (.branch (.leaf (30505)) (.leaf (31594)))) (.branch (.branch (.leaf (30232)) (.leaf (31321))) (.branch (.leaf (30777)) (.leaf (31867))))) (.branch (.branch (.branch (.leaf (30096)) (.leaf (31185))) (.branch (.leaf (30640)) (.leaf (31731)))) (.branch (.branch (.leaf (30369)) (.leaf (31457))) (.branch (.leaf (30913)) (.leaf (32003))))))

def originalLabels_rootoeoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeoeee) (originalLabels_rootoeoeeo)

def originalLabels_rootoeoeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (23)) (.leaf (32054))) (.leaf (30964))) (.branch (.leaf (30420)) (.leaf (31509)))) (.branch (.branch (.leaf (30147)) (.leaf (31236))) (.branch (.leaf (30692)) (.leaf (31782))))) (.branch (.branch (.branch (.leaf (30011)) (.leaf (31100))) (.branch (.leaf (30555)) (.leaf (31645)))) (.branch (.branch (.leaf (30284)) (.leaf (31372))) (.branch (.leaf (30828)) (.leaf (31918)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2001)) (.leaf (32122))) (.leaf (31032))) (.branch (.leaf (30488)) (.leaf (31577)))) (.branch (.branch (.leaf (30216)) (.leaf (31305))) (.branch (.leaf (30760)) (.leaf (31850))))) (.branch (.branch (.branch (.leaf (30079)) (.leaf (31168))) (.branch (.leaf (30623)) (.leaf (31714)))) (.branch (.branch (.leaf (30351)) (.leaf (31440))) (.branch (.leaf (30896)) (.leaf (31986))))))

def originalLabels_rootoeoeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1934)) (.leaf (32088))) (.leaf (30998))) (.branch (.leaf (30454)) (.leaf (31543)))) (.branch (.branch (.leaf (30181)) (.leaf (31270))) (.branch (.leaf (30726)) (.leaf (31816))))) (.branch (.branch (.branch (.leaf (30045)) (.leaf (31134))) (.branch (.leaf (30590)) (.leaf (31680)))) (.branch (.branch (.leaf (30318)) (.leaf (31407))) (.branch (.leaf (30862)) (.leaf (31952)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2035)) (.leaf (32156))) (.leaf (31066))) (.branch (.leaf (30522)) (.leaf (31611)))) (.branch (.branch (.leaf (30250)) (.leaf (31339))) (.branch (.leaf (30794)) (.leaf (31884))))) (.branch (.branch (.branch (.leaf (30113)) (.leaf (31203))) (.branch (.leaf (30658)) (.leaf (31748)))) (.branch (.branch (.leaf (30386)) (.leaf (31474))) (.branch (.leaf (30930)) (.leaf (32020))))))

def originalLabels_rootoeoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeoeoe) (originalLabels_rootoeoeoo)

def originalLabels_rootoeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeoee) (originalLabels_rootoeoeo)

def originalLabels_rootoeooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (15)) (.leaf (32046))) (.leaf (30955))) (.branch (.leaf (30412)) (.leaf (31500)))) (.branch (.branch (.leaf (30138)) (.leaf (31228))) (.branch (.leaf (30683)) (.leaf (31774))))) (.branch (.branch (.branch (.leaf (30002)) (.leaf (31092))) (.branch (.leaf (30547)) (.leaf (31637)))) (.branch (.branch (.leaf (30275)) (.leaf (31364))) (.branch (.leaf (30819)) (.leaf (31910)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1981)) (.leaf (32114))) (.leaf (31024))) (.branch (.leaf (30479)) (.leaf (31568)))) (.branch (.branch (.leaf (30207)) (.leaf (31296))) (.branch (.leaf (30752)) (.leaf (31842))))) (.branch (.branch (.branch (.leaf (30070)) (.leaf (31160))) (.branch (.leaf (30615)) (.leaf (31706)))) (.branch (.branch (.leaf (30343)) (.leaf (31432))) (.branch (.leaf (30888)) (.leaf (31978))))))

def originalLabels_rootoeooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1926)) (.leaf (32079))) (.leaf (30989))) (.branch (.leaf (30445)) (.leaf (31534)))) (.branch (.branch (.leaf (30173)) (.leaf (31262))) (.branch (.leaf (30717)) (.leaf (31807))))) (.branch (.branch (.branch (.leaf (30037)) (.leaf (31126))) (.branch (.leaf (30581)) (.leaf (31671)))) (.branch (.branch (.leaf (30309)) (.leaf (31398))) (.branch (.leaf (30853)) (.leaf (31943)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2027)) (.leaf (32148))) (.leaf (31058))) (.branch (.leaf (30513)) (.leaf (31602)))) (.branch (.branch (.leaf (30241)) (.leaf (31330))) (.branch (.leaf (30785)) (.leaf (31876))))) (.branch (.branch (.branch (.leaf (30104)) (.leaf (31194))) (.branch (.leaf (30649)) (.leaf (31739)))) (.branch (.branch (.leaf (30377)) (.leaf (31466))) (.branch (.leaf (30922)) (.leaf (32011))))))

def originalLabels_rootoeooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeooee) (originalLabels_rootoeooeo)

def originalLabels_rootoeoooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1909)) (.leaf (32063))) (.leaf (30972))) (.branch (.leaf (30428)) (.leaf (31517)))) (.branch (.branch (.leaf (30156)) (.leaf (31245))) (.branch (.leaf (30701)) (.leaf (31790))))) (.branch (.branch (.branch (.leaf (30020)) (.leaf (31108))) (.branch (.leaf (30564)) (.leaf (31654)))) (.branch (.branch (.leaf (30292)) (.leaf (31381))) (.branch (.leaf (30837)) (.leaf (31926)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2010)) (.leaf (32131))) (.leaf (31040))) (.branch (.leaf (30496)) (.leaf (31585)))) (.branch (.branch (.leaf (30224)) (.leaf (31313))) (.branch (.leaf (30768)) (.leaf (31858))))) (.branch (.branch (.branch (.leaf (30088)) (.leaf (31177))) (.branch (.leaf (30632)) (.leaf (31723)))) (.branch (.branch (.leaf (30360)) (.leaf (31449))) (.branch (.leaf (30904)) (.leaf (31995))))))

def originalLabels_rootoeoooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1943)) (.leaf (32097))) (.leaf (31006))) (.branch (.leaf (30462)) (.leaf (31551)))) (.branch (.branch (.leaf (30190)) (.leaf (31279))) (.branch (.leaf (30735)) (.leaf (31824))))) (.branch (.branch (.branch (.leaf (30054)) (.leaf (31143))) (.branch (.leaf (30598)) (.leaf (31688)))) (.branch (.branch (.leaf (30326)) (.leaf (31415))) (.branch (.leaf (30871)) (.leaf (31960)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2044)) (.leaf (32164))) (.leaf (31074))) (.branch (.leaf (30530)) (.leaf (31620)))) (.branch (.branch (.leaf (30258)) (.leaf (31347))) (.branch (.leaf (30802)) (.leaf (31893))))) (.branch (.branch (.branch (.leaf (30122)) (.leaf (31211))) (.branch (.leaf (30667)) (.leaf (31757)))) (.branch (.branch (.leaf (30394)) (.leaf (31483))) (.branch (.leaf (30939)) (.leaf (32028))))))

def originalLabels_rootoeooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeoooe) (originalLabels_rootoeoooo)

def originalLabels_rootoeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeooe) (originalLabels_rootoeooo)

def originalLabels_rootoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoeoe) (originalLabels_rootoeoo)

def originalLabels_rootoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoee) (originalLabels_rootoeo)

def originalLabels_rootooeeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (3)) (.leaf (32035))) (.leaf (30945))) (.branch (.leaf (30401)) (.leaf (31490)))) (.branch (.branch (.leaf (30128)) (.leaf (31218))) (.branch (.leaf (30673)) (.leaf (31763))))) (.branch (.branch (.branch (.leaf (10001)) (.leaf (31081))) (.branch (.leaf (30536)) (.leaf (31626)))) (.branch (.branch (.leaf (30264)) (.leaf (31354))) (.branch (.leaf (30809)) (.leaf (31899)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1951)) (.leaf (32103))) (.leaf (31013))) (.branch (.leaf (30468)) (.leaf (31558)))) (.branch (.branch (.leaf (30196)) (.leaf (31285))) (.branch (.leaf (30741)) (.leaf (31831))))) (.branch (.branch (.branch (.leaf (30060)) (.leaf (31150))) (.branch (.leaf (30605)) (.leaf (31695)))) (.branch (.branch (.leaf (30332)) (.leaf (31421))) (.branch (.leaf (30877)) (.leaf (31967))))))

def originalLabels_rootooeeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1915)) (.leaf (32069))) (.leaf (30979))) (.branch (.leaf (30435)) (.leaf (31524)))) (.branch (.branch (.leaf (30162)) (.leaf (31251))) (.branch (.leaf (30707)) (.leaf (31797))))) (.branch (.branch (.branch (.leaf (30026)) (.leaf (31115))) (.branch (.leaf (30570)) (.leaf (31660)))) (.branch (.branch (.leaf (30298)) (.leaf (31388))) (.branch (.leaf (30843)) (.leaf (31933)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2016)) (.leaf (32137))) (.leaf (31047))) (.branch (.leaf (30503)) (.leaf (31592)))) (.branch (.branch (.leaf (30230)) (.leaf (31319))) (.branch (.leaf (30775)) (.leaf (31865))))) (.branch (.branch (.branch (.leaf (30094)) (.leaf (31183))) (.branch (.leaf (30638)) (.leaf (31729)))) (.branch (.branch (.leaf (30366)) (.leaf (31455))) (.branch (.leaf (30911)) (.leaf (32001))))))

def originalLabels_rootooeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootooeeee) (originalLabels_rootooeeeo)

def originalLabels_rootooeeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (21)) (.leaf (32052))) (.leaf (30962))) (.branch (.leaf (30418)) (.leaf (31507)))) (.branch (.branch (.leaf (30145)) (.leaf (31234))) (.branch (.leaf (30690)) (.leaf (31780))))) (.branch (.branch (.branch (.leaf (30009)) (.leaf (31098))) (.branch (.leaf (30553)) (.leaf (31643)))) (.branch (.branch (.leaf (30282)) (.leaf (31370))) (.branch (.leaf (30826)) (.leaf (31916)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1987)) (.leaf (32120))) (.leaf (31030))) (.branch (.leaf (30486)) (.leaf (31575)))) (.branch (.branch (.leaf (30214)) (.leaf (31302))) (.branch (.leaf (30758)) (.leaf (31848))))) (.branch (.branch (.branch (.leaf (30077)) (.leaf (31166))) (.branch (.leaf (30621)) (.leaf (31712)))) (.branch (.branch (.leaf (30349)) (.leaf (31438))) (.branch (.leaf (30894)) (.leaf (31984))))))

def originalLabels_rootooeeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1932)) (.leaf (32086))) (.leaf (30996))) (.branch (.leaf (30451)) (.leaf (31541)))) (.branch (.branch (.leaf (30179)) (.leaf (31268))) (.branch (.leaf (30724)) (.leaf (31814))))) (.branch (.branch (.branch (.leaf (30043)) (.leaf (31132))) (.branch (.leaf (30588)) (.leaf (31677)))) (.branch (.branch (.leaf (30316)) (.leaf (31405))) (.branch (.leaf (30860)) (.leaf (31950)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2033)) (.leaf (32154))) (.leaf (31064))) (.branch (.leaf (30520)) (.leaf (31609)))) (.branch (.branch (.leaf (30248)) (.leaf (31336))) (.branch (.leaf (30792)) (.leaf (31882))))) (.branch (.branch (.branch (.leaf (30111)) (.leaf (31200))) (.branch (.leaf (30656)) (.leaf (31746)))) (.branch (.branch (.leaf (30384)) (.leaf (31472))) (.branch (.leaf (30928)) (.leaf (32018))))))

def originalLabels_rootooeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootooeeoe) (originalLabels_rootooeeoo)

def originalLabels_rootooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootooeee) (originalLabels_rootooeeo)

def originalLabels_rootooeoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (13)) (.leaf (32043))) (.leaf (30953))) (.branch (.leaf (30409)) (.leaf (31498)))) (.branch (.branch (.leaf (30136)) (.leaf (31226))) (.branch (.leaf (30681)) (.leaf (31771))))) (.branch (.branch (.branch (.leaf (30000)) (.leaf (31090))) (.branch (.leaf (30545)) (.leaf (31634)))) (.branch (.branch (.leaf (30273)) (.leaf (31362))) (.branch (.leaf (30817)) (.leaf (31907)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1979)) (.leaf (32112))) (.leaf (31022))) (.branch (.leaf (30477)) (.leaf (31566)))) (.branch (.branch (.leaf (30205)) (.leaf (31294))) (.branch (.leaf (30749)) (.leaf (31839))))) (.branch (.branch (.branch (.leaf (30068)) (.leaf (31158))) (.branch (.leaf (30613)) (.leaf (31703)))) (.branch (.branch (.leaf (30341)) (.leaf (31430))) (.branch (.leaf (30885)) (.leaf (31975))))))

def originalLabels_rootooeoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1924)) (.leaf (32077))) (.leaf (30987))) (.branch (.leaf (30443)) (.leaf (31532)))) (.branch (.branch (.leaf (30171)) (.leaf (31260))) (.branch (.leaf (30715)) (.leaf (31805))))) (.branch (.branch (.branch (.leaf (30035)) (.leaf (31124))) (.branch (.leaf (30579)) (.leaf (31669)))) (.branch (.branch (.leaf (30307)) (.leaf (31396))) (.branch (.leaf (30851)) (.leaf (31941)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2025)) (.leaf (32145))) (.leaf (31056))) (.branch (.leaf (30511)) (.leaf (31600)))) (.branch (.branch (.leaf (30239)) (.leaf (31328))) (.branch (.leaf (30783)) (.leaf (31873))))) (.branch (.branch (.branch (.leaf (30102)) (.leaf (31192))) (.branch (.leaf (30647)) (.leaf (31737)))) (.branch (.branch (.leaf (30375)) (.leaf (31464))) (.branch (.leaf (30919)) (.leaf (32009))))))

def originalLabels_rootooeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootooeoee) (originalLabels_rootooeoeo)

def originalLabels_rootooeooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (29)) (.leaf (32061))) (.leaf (30970))) (.branch (.leaf (30426)) (.leaf (31515)))) (.branch (.branch (.leaf (30154)) (.leaf (31243))) (.branch (.leaf (30698)) (.leaf (31788))))) (.branch (.branch (.branch (.leaf (30017)) (.leaf (31106))) (.branch (.leaf (30562)) (.leaf (31652)))) (.branch (.branch (.leaf (30290)) (.leaf (31379))) (.branch (.leaf (30834)) (.leaf (31924)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2007)) (.leaf (32129))) (.leaf (31038))) (.branch (.leaf (30494)) (.leaf (31583)))) (.branch (.branch (.leaf (30222)) (.leaf (31311))) (.branch (.leaf (30766)) (.leaf (31856))))) (.branch (.branch (.branch (.leaf (30086)) (.leaf (31175))) (.branch (.leaf (30630)) (.leaf (31720)))) (.branch (.branch (.leaf (30358)) (.leaf (31447))) (.branch (.leaf (30902)) (.leaf (31993))))))

def originalLabels_rootooeooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1941)) (.leaf (32094))) (.leaf (31004))) (.branch (.leaf (30460)) (.leaf (31549)))) (.branch (.branch (.leaf (30187)) (.leaf (31277))) (.branch (.leaf (30732)) (.leaf (31822))))) (.branch (.branch (.branch (.leaf (30051)) (.leaf (31141))) (.branch (.leaf (30596)) (.leaf (31686)))) (.branch (.branch (.leaf (30324)) (.leaf (31413))) (.branch (.leaf (30868)) (.leaf (31958)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2042)) (.leaf (32162))) (.leaf (31072))) (.branch (.leaf (30528)) (.leaf (31617)))) (.branch (.branch (.leaf (30256)) (.leaf (31345))) (.branch (.leaf (30800)) (.leaf (31890))))) (.branch (.branch (.branch (.leaf (30120)) (.leaf (31209))) (.branch (.leaf (30664)) (.leaf (31754)))) (.branch (.branch (.leaf (30392)) (.leaf (31481))) (.branch (.leaf (30937)) (.leaf (32026))))))

def originalLabels_rootooeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootooeooe) (originalLabels_rootooeooo)

def originalLabels_rootooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootooeoe) (originalLabels_rootooeoo)

def originalLabels_rootooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootooee) (originalLabels_rootooeo)

def originalLabels_rootoooeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (9)) (.leaf (32039))) (.leaf (30949))) (.branch (.leaf (30405)) (.leaf (31494)))) (.branch (.branch (.leaf (30132)) (.leaf (31222))) (.branch (.leaf (30677)) (.leaf (31767))))) (.branch (.branch (.branch (.leaf (10005)) (.leaf (31085))) (.branch (.leaf (30541)) (.leaf (31630)))) (.branch (.branch (.leaf (30268)) (.leaf (31358))) (.branch (.leaf (30813)) (.leaf (31903)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1973)) (.leaf (32108))) (.leaf (31017))) (.branch (.leaf (30473)) (.leaf (31562)))) (.branch (.branch (.leaf (30200)) (.leaf (31290))) (.branch (.leaf (30745)) (.leaf (31835))))) (.branch (.branch (.branch (.leaf (30064)) (.leaf (31154))) (.branch (.leaf (30609)) (.leaf (31699)))) (.branch (.branch (.leaf (30336)) (.leaf (31426))) (.branch (.leaf (30881)) (.leaf (31971))))))

def originalLabels_rootoooeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1920)) (.leaf (32073))) (.leaf (30983))) (.branch (.leaf (30439)) (.leaf (31528)))) (.branch (.branch (.leaf (30166)) (.leaf (31255))) (.branch (.leaf (30711)) (.leaf (31801))))) (.branch (.branch (.branch (.leaf (30031)) (.leaf (31119))) (.branch (.leaf (30575)) (.leaf (31665)))) (.branch (.branch (.leaf (30302)) (.leaf (31392))) (.branch (.leaf (30847)) (.leaf (31937)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2021)) (.leaf (32141))) (.leaf (31051))) (.branch (.leaf (30507)) (.leaf (31596)))) (.branch (.branch (.leaf (30235)) (.leaf (31323))) (.branch (.leaf (30779)) (.leaf (31869))))) (.branch (.branch (.branch (.leaf (30098)) (.leaf (31187))) (.branch (.leaf (30643)) (.leaf (31733)))) (.branch (.branch (.leaf (30371)) (.leaf (31459))) (.branch (.leaf (30915)) (.leaf (32005))))))

def originalLabels_rootoooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoooeee) (originalLabels_rootoooeeo)

def originalLabels_rootoooeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (25)) (.leaf (32056))) (.leaf (30966))) (.branch (.leaf (30422)) (.leaf (31511)))) (.branch (.branch (.leaf (30149)) (.leaf (31238))) (.branch (.leaf (30694)) (.leaf (31784))))) (.branch (.branch (.branch (.leaf (30013)) (.leaf (31102))) (.branch (.leaf (30558)) (.leaf (31648)))) (.branch (.branch (.leaf (30286)) (.leaf (31374))) (.branch (.leaf (30830)) (.leaf (31920)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2003)) (.leaf (32124))) (.leaf (31034))) (.branch (.leaf (30490)) (.leaf (31579)))) (.branch (.branch (.leaf (30218)) (.leaf (31307))) (.branch (.leaf (30762)) (.leaf (31852))))) (.branch (.branch (.branch (.leaf (30081)) (.leaf (31171))) (.branch (.leaf (30626)) (.leaf (31716)))) (.branch (.branch (.leaf (30353)) (.leaf (31442))) (.branch (.leaf (30898)) (.leaf (31988))))))

def originalLabels_rootoooeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1936)) (.leaf (32090))) (.leaf (31000))) (.branch (.leaf (30456)) (.leaf (31545)))) (.branch (.branch (.leaf (30183)) (.leaf (31272))) (.branch (.leaf (30728)) (.leaf (31818))))) (.branch (.branch (.branch (.leaf (30047)) (.leaf (31136))) (.branch (.leaf (30592)) (.leaf (31682)))) (.branch (.branch (.leaf (30320)) (.leaf (31409))) (.branch (.leaf (30864)) (.leaf (31954)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2037)) (.leaf (32158))) (.leaf (31068))) (.branch (.leaf (30524)) (.leaf (31613)))) (.branch (.branch (.leaf (30252)) (.leaf (31341))) (.branch (.leaf (30796)) (.leaf (31886))))) (.branch (.branch (.branch (.leaf (30115)) (.leaf (31205))) (.branch (.leaf (30660)) (.leaf (31750)))) (.branch (.branch (.leaf (30388)) (.leaf (31477))) (.branch (.leaf (30932)) (.leaf (32022))))))

def originalLabels_rootoooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoooeoe) (originalLabels_rootoooeoo)

def originalLabels_rootoooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoooee) (originalLabels_rootoooeo)

def originalLabels_rootooooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (17)) (.leaf (32048))) (.leaf (30957))) (.branch (.leaf (30414)) (.leaf (31503)))) (.branch (.branch (.leaf (30141)) (.leaf (31230))) (.branch (.leaf (30685)) (.leaf (31776))))) (.branch (.branch (.branch (.leaf (30004)) (.leaf (31094))) (.branch (.leaf (30549)) (.leaf (31639)))) (.branch (.branch (.leaf (30277)) (.leaf (31366))) (.branch (.leaf (30822)) (.leaf (31912)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (1983)) (.leaf (32116))) (.leaf (31026))) (.branch (.leaf (30481)) (.leaf (31571)))) (.branch (.branch (.leaf (30209)) (.leaf (31298))) (.branch (.leaf (30754)) (.leaf (31844))))) (.branch (.branch (.branch (.leaf (30073)) (.leaf (31162))) (.branch (.leaf (30617)) (.leaf (31708)))) (.branch (.branch (.leaf (30345)) (.leaf (31434))) (.branch (.leaf (30890)) (.leaf (31980))))))

def originalLabels_rootooooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1928)) (.leaf (32081))) (.leaf (30991))) (.branch (.leaf (30447)) (.leaf (31536)))) (.branch (.branch (.leaf (30175)) (.leaf (31264))) (.branch (.leaf (30719)) (.leaf (31810))))) (.branch (.branch (.branch (.leaf (30039)) (.leaf (31128))) (.branch (.leaf (30583)) (.leaf (31673)))) (.branch (.branch (.leaf (30311)) (.leaf (31400))) (.branch (.leaf (30855)) (.leaf (31945)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2029)) (.leaf (32150))) (.leaf (31060))) (.branch (.leaf (30516)) (.leaf (31604)))) (.branch (.branch (.leaf (30243)) (.leaf (31332))) (.branch (.leaf (30787)) (.leaf (31878))))) (.branch (.branch (.branch (.leaf (30107)) (.leaf (31196))) (.branch (.leaf (30651)) (.leaf (31741)))) (.branch (.branch (.leaf (30380)) (.leaf (31468))) (.branch (.leaf (30924)) (.leaf (32013))))))

def originalLabels_rootooooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootooooee) (originalLabels_rootooooeo)

def originalLabels_rootoooooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1911)) (.leaf (32065))) (.leaf (30974))) (.branch (.leaf (30430)) (.leaf (31520)))) (.branch (.branch (.leaf (30158)) (.leaf (31247))) (.branch (.leaf (30703)) (.leaf (31793))))) (.branch (.branch (.branch (.leaf (30022)) (.leaf (31111))) (.branch (.leaf (30566)) (.leaf (31656)))) (.branch (.branch (.leaf (30294)) (.leaf (31383))) (.branch (.leaf (30839)) (.leaf (31929)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (2012)) (.leaf (32133))) (.leaf (31043))) (.branch (.leaf (30498)) (.leaf (31587)))) (.branch (.branch (.leaf (30226)) (.leaf (31315))) (.branch (.leaf (30770)) (.leaf (31860))))) (.branch (.branch (.branch (.leaf (30090)) (.leaf (31179))) (.branch (.leaf (30634)) (.leaf (31725)))) (.branch (.branch (.leaf (30362)) (.leaf (31451))) (.branch (.leaf (30906)) (.leaf (31997))))))

def originalLabels_rootoooooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (1946)) (.leaf (32099))) (.leaf (31009))) (.branch (.leaf (30464)) (.leaf (31554)))) (.branch (.branch (.leaf (30192)) (.leaf (31281))) (.branch (.leaf (30737)) (.leaf (31826))))) (.branch (.branch (.branch (.leaf (30056)) (.leaf (31145))) (.branch (.leaf (30600)) (.leaf (31691)))) (.branch (.branch (.leaf (30328)) (.leaf (31417))) (.branch (.leaf (30873)) (.leaf (31962)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (3000)) (.leaf (32167))) (.leaf (31077))) (.branch (.leaf (30532)) (.leaf (31622)))) (.branch (.branch (.leaf (30260)) (.leaf (31349))) (.branch (.leaf (30804)) (.leaf (31895))))) (.branch (.branch (.branch (.leaf (30124)) (.leaf (31213))) (.branch (.leaf (30669)) (.leaf (31759)))) (.branch (.branch (.leaf (30397)) (.leaf (31485))) (.branch (.leaf (30941)) (.leaf (32030))))))

def originalLabels_rootooooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoooooe) (originalLabels_rootoooooo)

def originalLabels_rootoooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootooooe) (originalLabels_rootooooo)

def originalLabels_rootooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoooe) (originalLabels_rootoooo)

def originalLabels_rootoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootooe) (originalLabels_rootooo)

def originalLabels_rooto : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_rootoe) (originalLabels_rootoo)

def originalLabels_root : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (originalLabels_roote) (originalLabels_rooto)

def originalLabels : OpenTuring.Encoding.LookupTree (Nat) := originalLabels_root

def instructions_rooteeeeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 6 2 1)) (.leaf (.decNZ 5 2049 2044))) (.leaf (.decNZ 5 1026 1025))) (.branch (.leaf (.decNZ 4 515 513)) (.leaf (.decNZ 0 1538 1537)))) (.branch (.branch (.leaf (.decNZ 6 262 257)) (.leaf (.decNZ 1 1282 1281))) (.branch (.leaf (.inc 1 766)) (.leaf (.decNZ 5 1794 1793))))) (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 6 129)) (.leaf (.inc 1 2174))) (.leaf (.inc 1 1150))) (.branch (.leaf (.inc 0 638)) (.leaf (.inc 5 1665)))) (.branch (.branch (.leaf (.decNZ 0 386 385)) (.leaf (.decNZ 1 1410 1409))) (.branch (.leaf (.decNZ 1 898 897)) (.leaf (.decNZ 5 1922 1921)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 130)) (.leaf (.inc 1 2113))) (.leaf (.inc 1 1089))) (.branch (.leaf (.decNZ 5 578 577)) (.leaf (.inc 6 1599)))) (.branch (.branch (.leaf (.decNZ 6 322 321)) (.leaf (.decNZ 5 1346 1345))) (.branch (.leaf (.inc 5 833)) (.leaf (.decNZ 5 1857 1852))))) (.branch (.branch (.branch (.leaf (.decNZ 6 198 193)) (.leaf (.inc 5 1215))) (.branch (.leaf (.decNZ 5 705 700)) (.leaf (.decNZ 2 1731 1729)))) (.branch (.branch (.leaf (.decNZ 0 450 449)) (.leaf (.inc 6 1471))) (.branch (.leaf (.inc 5 961)) (.leaf (.decNZ 5 1985 1980))))))

def instructions_rooteeeeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 34 33)) (.leaf (.decNZ 5 2082 2081))) (.leaf (.decNZ 5 1057 1052))) (.branch (.leaf (.inc 5 543)) (.leaf (.decNZ 2 1571 1569)))) (.branch (.branch (.leaf (.decNZ 6 290 289)) (.leaf (.inc 5 1307))) (.branch (.leaf (.inc 5 801)) (.leaf (.inc 1 1822))))) (.branch (.branch (.branch (.leaf (.inc 5 159)) (.leaf (.inc 1 1182))) (.branch (.leaf (.inc 6 671)) (.leaf (.decNZ 5 1698 1697)))) (.branch (.branch (.leaf (.decNZ 0 418 417)) (.leaf (.decNZ 1 1442 1441))) (.branch (.leaf (.inc 5 929)) (.leaf (.inc 1 1950)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 97)) (.leaf (.decNZ 5 2146 2145))) (.leaf (.inc 1 1118))) (.branch (.leaf (.decNZ 0 610 609)) (.leaf (.decNZ 0 1635 1633)))) (.branch (.branch (.leaf (.inc 6 351)) (.leaf (.inc 5 1371))) (.branch (.leaf (.decNZ 5 865 860)) (.leaf (.decNZ 5 1889 1884))))) (.branch (.branch (.branch (.leaf (.decNZ 6 230 225)) (.leaf (.inc 5 1243))) (.branch (.leaf (.inc 6 735)) (.leaf (.inc 1 1758)))) (.branch (.branch (.leaf (.decNZ 5 482 481)) (.leaf (.inc 5 1503))) (.branch (.leaf (.decNZ 5 993 988)) (.leaf (.decNZ 5 2018 2017))))))

def instructions_rooteeeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeeeee) (instructions_rooteeeeeo)

def instructions_rooteeeeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 7 22 17)) (.leaf (.inc 1 2062))) (.leaf (.decNZ 0 1043 1041))) (.branch (.leaf (.inc 5 529)) (.leaf (.inc 6 1551)))) (.branch (.branch (.leaf (.inc 1 270)) (.leaf (.decNZ 0 1298 1297))) (.branch (.leaf (.decNZ 5 785 780)) (.leaf (.decNZ 6 1814 1809))))) (.branch (.branch (.branch (.leaf (.decNZ 1 146 145)) (.leaf (.decNZ 6 1174 1169))) (.branch (.leaf (.inc 1 657)) (.leaf (.inc 1 1681)))) (.branch (.branch (.leaf (.decNZ 1 402 401)) (.leaf (.decNZ 0 1426 1425))) (.branch (.leaf (.decNZ 2 915 913)) (.leaf (.decNZ 6 1942 1937)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 82 81)) (.leaf (.decNZ 0 2130 2129))) (.leaf (.decNZ 6 1110 1105))) (.branch (.leaf (.decNZ 5 593 588)) (.leaf (.inc 1 1617)))) (.branch (.branch (.leaf (.inc 5 335)) (.leaf (.inc 0 1358))) (.branch (.leaf (.inc 1 846)) (.leaf (.inc 1 1870))))) (.branch (.branch (.branch (.leaf (.inc 1 206)) (.leaf (.inc 6 1231))) (.branch (.leaf (.inc 1 721)) (.leaf (.inc 5 1745)))) (.branch (.branch (.leaf (.inc 5 459)) (.leaf (.decNZ 0 1490 1489))) (.branch (.leaf (.inc 1 974)) (.leaf (.inc 1 1998))))))

def instructions_rooteeeeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 47)) (.leaf (.decNZ 0 2099 2097))) (.leaf (.inc 5 1071))) (.branch (.leaf (.inc 0 558)) (.leaf (.decNZ 1 1586 1585)))) (.branch (.branch (.leaf (.decNZ 5 306 305)) (.leaf (.inc 5 1327))) (.branch (.leaf (.inc 5 815)) (.leaf (.inc 1 1841))))) (.branch (.branch (.branch (.leaf (.inc 0 174)) (.leaf (.decNZ 6 1202 1201))) (.branch (.leaf (.inc 5 687)) (.leaf (.inc 0 1710)))) (.branch (.branch (.leaf (.decNZ 1 434 433)) (.leaf (.inc 5 1455))) (.branch (.leaf (.inc 5 943)) (.leaf (.decNZ 0 1971 1969)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 114 113)) (.leaf (.decNZ 6 2166 2161))) (.leaf (.decNZ 6 1142 1137))) (.branch (.leaf (.inc 6 623)) (.leaf (.decNZ 5 1649 1644)))) (.branch (.branch (.leaf (.decNZ 1 370 369)) (.leaf (.inc 0 1390))) (.branch (.leaf (.inc 5 879)) (.leaf (.inc 0 1902))))) (.branch (.branch (.branch (.leaf (.inc 1 238)) (.leaf (.inc 0 1262))) (.branch (.leaf (.inc 5 751)) (.leaf (.decNZ 5 1777 1772)))) (.branch (.branch (.leaf (.inc 6 495)) (.leaf (.inc 1 1521))) (.branch (.leaf (.inc 1 1006)) (.leaf (.decNZ 0 2035 2033))))))

def instructions_rooteeeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeeeoe) (instructions_rooteeeeoo)

def instructions_rooteeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeeee) (instructions_rooteeeeo)

def instructions_rooteeeoee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 0 6)) (.leaf (.inc 0 2054))) (.leaf (.decNZ 0 1034 1033))) (.branch (.leaf (.decNZ 5 522 521)) (.leaf (.inc 5 1543)))) (.branch (.branch (.leaf (.inc 1 265)) (.leaf (.decNZ 5 1290 1289))) (.branch (.leaf (.inc 5 771)) (.leaf (.decNZ 5 1802 1801))))) (.branch (.branch (.branch (.leaf (.decNZ 5 137 132)) (.leaf (.decNZ 5 1161 1156))) (.branch (.leaf (.decNZ 6 654 649)) (.leaf (.inc 0 1670)))) (.branch (.branch (.leaf (.decNZ 0 395 393)) (.leaf (.decNZ 5 1418 1417))) (.branch (.leaf (.inc 1 905)) (.leaf (.decNZ 5 1930 1929)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.halt)) (.leaf (.decNZ 4 2123 2121))) (.leaf (.decNZ 5 1097 1092))) (.branch (.leaf (.inc 1 585)) (.leaf (.inc 6 1607)))) (.branch (.branch (.leaf (.decNZ 0 330 329)) (.leaf (.inc 5 1353))) (.branch (.leaf (.inc 0 838)) (.leaf (.inc 0 1862))))) (.branch (.branch (.branch (.leaf (.inc 1 201)) (.leaf (.inc 4 1223))) (.branch (.leaf (.decNZ 6 718 713)) (.leaf (.decNZ 5 1738 1737)))) (.branch (.branch (.leaf (.decNZ 0 459 457)) (.leaf (.inc 1 1481))) (.branch (.leaf (.inc 0 966)) (.leaf (.inc 0 1990))))))

def instructions_rooteeeoeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 41)) (.leaf (.decNZ 0 2090 2089))) (.leaf (.inc 5 1063))) (.branch (.leaf (.inc 0 550)) (.leaf (.decNZ 0 1578 1577)))) (.branch (.branch (.leaf (.decNZ 0 298 297)) (.leaf (.decNZ 5 1321 1316))) (.branch (.leaf (.inc 5 807)) (.leaf (.inc 6 1831))))) (.branch (.branch (.branch (.leaf (.inc 6 167)) (.leaf (.decNZ 5 1193 1188))) (.branch (.leaf (.inc 1 681)) (.leaf (.inc 5 1705)))) (.branch (.branch (.leaf (.decNZ 0 427 425)) (.leaf (.decNZ 5 1450 1449))) (.branch (.leaf (.inc 5 935)) (.leaf (.decNZ 0 1962 1961)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 4 107 105)) (.leaf (.decNZ 5 2154 2153))) (.leaf (.decNZ 5 1129 1124))) (.branch (.leaf (.inc 5 615)) (.leaf (.inc 5 1635)))) (.branch (.branch (.leaf (.inc 1 361)) (.leaf (.decNZ 5 1385 1380))) (.branch (.leaf (.inc 5 871)) (.leaf (.inc 0 1894))))) (.branch (.branch (.branch (.leaf (.inc 1 233)) (.leaf (.decNZ 5 1257 1252))) (.branch (.leaf (.inc 1 745)) (.leaf (.inc 5 1763)))) (.branch (.branch (.leaf (.inc 5 487)) (.leaf (.inc 5 1511))) (.branch (.leaf (.inc 0 998)) (.leaf (.decNZ 0 2026 2025))))))

def instructions_rooteeeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeeoee) (instructions_rooteeeoeo)

def instructions_rooteeeooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 26 25)) (.leaf (.decNZ 1 2074 2073))) (.leaf (.inc 5 1043))) (.branch (.leaf (.inc 5 535)) (.leaf (.inc 1 1561)))) (.branch (.branch (.leaf (.decNZ 5 281 276)) (.leaf (.decNZ 0 1307 1305))) (.branch (.leaf (.decNZ 5 794 793)) (.leaf (.inc 1 1817))))) (.branch (.branch (.branch (.leaf (.decNZ 5 154 153)) (.leaf (.inc 1 1177))) (.branch (.leaf (.inc 1 662)) (.leaf (.decNZ 2 1691 1689)))) (.branch (.branch (.leaf (.decNZ 5 410 409)) (.leaf (.decNZ 0 1435 1433))) (.branch (.leaf (.decNZ 5 922 921)) (.leaf (.inc 1 1945)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 0 86)) (.leaf (.decNZ 1 2138 2137))) (.leaf (.inc 1 1113))) (.branch (.leaf (.decNZ 6 602 601)) (.leaf (.decNZ 0 1626 1625)))) (.branch (.branch (.leaf (.inc 4 343)) (.leaf (.inc 1 1366))) (.branch (.leaf (.inc 5 851)) (.leaf (.inc 5 1875))))) (.branch (.branch (.branch (.leaf (.decNZ 5 217 212)) (.leaf (.inc 1 1241))) (.branch (.leaf (.inc 1 726)) (.leaf (.inc 0 1750)))) (.branch (.branch (.leaf (.decNZ 5 473 468)) (.leaf (.decNZ 0 1499 1497))) (.branch (.leaf (.inc 5 979)) (.leaf (.decNZ 1 2010 2009))))))

def instructions_rooteeeooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 55)) (.leaf (.inc 0 2102))) (.leaf (.inc 1 1081))) (.branch (.leaf (.decNZ 5 570 569)) (.leaf (.inc 5 1591)))) (.branch (.branch (.leaf (.decNZ 5 314 313)) (.leaf (.inc 5 1335))) (.branch (.leaf (.decNZ 5 826 825)) (.leaf (.inc 5 1843))))) (.branch (.branch (.branch (.leaf (.inc 0 182)) (.leaf (.decNZ 0 1210 1209))) (.branch (.leaf (.inc 2 695)) (.leaf (.inc 1 1721)))) (.branch (.branch (.leaf (.decNZ 5 442 441)) (.leaf (.inc 4 1463))) (.branch (.leaf (.decNZ 5 954 953)) (.leaf (.inc 5 1971)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 1 122 121)) (.leaf (.inc 1 2169))) (.leaf (.inc 1 1145))) (.branch (.leaf (.inc 0 630)) (.leaf (.decNZ 5 1658 1657)))) (.branch (.branch (.leaf (.decNZ 5 378 377)) (.leaf (.inc 1 1398))) (.branch (.leaf (.decNZ 0 890 889)) (.leaf (.inc 0 1910))))) (.branch (.branch (.branch (.leaf (.decNZ 5 249 244)) (.leaf (.inc 1 1270))) (.branch (.leaf (.inc 0 758)) (.leaf (.decNZ 5 1786 1785)))) (.branch (.branch (.leaf (.inc 1 505)) (.leaf (.decNZ 6 1530 1529))) (.branch (.leaf (.decNZ 1 1018 1017)) (.leaf (.inc 5 2035))))))

def instructions_rooteeeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeeooe) (instructions_rooteeeooo)

def instructions_rooteeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeeoe) (instructions_rooteeeoo)

def instructions_rooteee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeee) (instructions_rooteeeo)

def instructions_rooteeoeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 4 131 5)) (.leaf (.decNZ 6 2054 2053))) (.leaf (.inc 0 1026))) (.branch (.leaf (.inc 4 515)) (.leaf (.inc 1 1538)))) (.branch (.branch (.leaf (.inc 5 259)) (.leaf (.inc 6 1283))) (.branch (.leaf (.decNZ 5 774 773)) (.leaf (.inc 5 1791))))) (.branch (.branch (.branch (.leaf (.decNZ 5 134 133)) (.leaf (.decNZ 5 1158 1157))) (.branch (.leaf (.decNZ 0 647 645)) (.leaf (.decNZ 6 1670 1669)))) (.branch (.branch (.leaf (.inc 0 386)) (.leaf (.inc 6 1411))) (.branch (.leaf (.inc 1 901)) (.leaf (.inc 5 1919)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 67)) (.leaf (.inc 5 2115))) (.leaf (.decNZ 5 1094 1093))) (.branch (.leaf (.decNZ 5 581 576)) (.leaf (.decNZ 0 1606 1605)))) (.branch (.branch (.leaf (.inc 0 322)) (.leaf (.decNZ 5 1349 1344))) (.branch (.leaf (.decNZ 6 838 837)) (.leaf (.decNZ 6 1862 1861))))) (.branch (.branch (.branch (.leaf (.inc 5 195)) (.leaf (.decNZ 4 1223 1221))) (.branch (.leaf (.inc 5 709)) (.leaf (.inc 2 1731)))) (.branch (.branch (.leaf (.inc 0 450)) (.leaf (.decNZ 1 1478 1477))) (.branch (.leaf (.decNZ 6 966 965)) (.leaf (.decNZ 6 1990 1989))))))

def instructions_rooteeoeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 37 32)) (.leaf (.inc 0 2082))) (.leaf (.decNZ 6 1066 1061))) (.branch (.leaf (.inc 1 546)) (.leaf (.inc 2 1571)))) (.branch (.branch (.leaf (.inc 0 290)) (.leaf (.decNZ 5 1318 1317))) (.branch (.leaf (.decNZ 6 810 805)) (.leaf (.decNZ 0 1830 1829))))) (.branch (.branch (.branch (.leaf (.decNZ 1 166 165)) (.leaf (.decNZ 5 1190 1189))) (.branch (.leaf (.decNZ 1 678 677)) (.leaf (.decNZ 5 1701 1696)))) (.branch (.branch (.leaf (.inc 0 418)) (.leaf (.inc 6 1443))) (.branch (.leaf (.decNZ 6 938 933)) (.leaf (.inc 0 1954)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 99)) (.leaf (.inc 5 2143))) (.leaf (.decNZ 5 1126 1125))) (.branch (.leaf (.inc 1 610)) (.leaf (.decNZ 5 1638 1637)))) (.branch (.branch (.leaf (.decNZ 1 358 357)) (.leaf (.decNZ 5 1382 1381))) (.branch (.leaf (.decNZ 6 874 869)) (.leaf (.decNZ 6 1894 1893))))) (.branch (.branch (.branch (.leaf (.inc 5 227)) (.leaf (.decNZ 5 1254 1253))) (.branch (.leaf (.decNZ 1 742 741)) (.leaf (.decNZ 5 1766 1765)))) (.branch (.branch (.leaf (.decNZ 5 485 480)) (.leaf (.inc 1 1509))) (.branch (.leaf (.decNZ 6 998 997)) (.leaf (.inc 0 2018))))))

def instructions_rooteeoee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeoeee) (instructions_rooteeoeeo)

def instructions_rooteeoeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 19)) (.leaf (.inc 5 2067))) (.leaf (.decNZ 5 1046 1045))) (.branch (.leaf (.decNZ 6 538 533)) (.leaf (.decNZ 5 1558 1557)))) (.branch (.branch (.leaf (.decNZ 5 278 277)) (.leaf (.inc 0 1298))) (.branch (.leaf (.inc 1 789)) (.leaf (.inc 5 1811))))) (.branch (.branch (.branch (.leaf (.inc 6 147)) (.leaf (.inc 5 1171))) (.branch (.leaf (.inc 5 659)) (.leaf (.inc 5 1683)))) (.branch (.branch (.leaf (.inc 6 403)) (.leaf (.inc 0 1426))) (.branch (.leaf (.inc 2 915)) (.leaf (.inc 5 1939)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 6 86 85)) (.leaf (.inc 6 2131))) (.leaf (.inc 5 1107))) (.branch (.leaf (.inc 5 597)) (.leaf (.inc 0 1618)))) (.branch (.branch (.leaf (.decNZ 4 343 341)) (.leaf (.decNZ 0 1366 1365))) (.branch (.leaf (.decNZ 5 854 853)) (.leaf (.decNZ 5 1878 1877))))) (.branch (.branch (.branch (.leaf (.decNZ 5 214 213)) (.leaf (.decNZ 1 1238 1237))) (.branch (.leaf (.inc 5 723)) (.leaf (.decNZ 6 1750 1749)))) (.branch (.branch (.leaf (.decNZ 5 470 469)) (.leaf (.inc 0 1490))) (.branch (.leaf (.decNZ 5 982 981)) (.leaf (.inc 5 2003))))))

def instructions_rooteeoeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 53)) (.leaf (.decNZ 6 2102 2101))) (.leaf (.inc 1 1074))) (.branch (.leaf (.decNZ 0 567 565)) (.leaf (.inc 1 1589)))) (.branch (.branch (.leaf (.inc 5 303)) (.leaf (.inc 1 1333))) (.branch (.leaf (.inc 1 818)) (.leaf (.decNZ 5 1846 1845))))) (.branch (.branch (.branch (.leaf (.decNZ 0 182 181)) (.leaf (.inc 0 1202))) (.branch (.leaf (.decNZ 2 695 693)) (.leaf (.decNZ 0 1718 1717)))) (.branch (.branch (.leaf (.inc 6 435)) (.leaf (.decNZ 4 1463 1461))) (.branch (.leaf (.inc 1 946)) (.leaf (.decNZ 5 1974 1973)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 6 115)) (.leaf (.inc 5 2163))) (.leaf (.inc 5 1139))) (.branch (.leaf (.decNZ 5 630 629)) (.leaf (.inc 1 1653)))) (.branch (.branch (.leaf (.inc 6 371)) (.leaf (.decNZ 0 1398 1397))) (.branch (.leaf (.inc 1 882)) (.leaf (.decNZ 0 1910 1909))))) (.branch (.branch (.branch (.leaf (.decNZ 5 246 245)) (.leaf (.decNZ 0 1270 1269))) (.branch (.leaf (.decNZ 6 758 757)) (.leaf (.inc 1 1781)))) (.branch (.branch (.leaf (.decNZ 5 502 501)) (.leaf (.inc 5 1523))) (.branch (.leaf (.inc 5 1011)) (.leaf (.decNZ 5 2038 2037))))))

def instructions_rooteeoeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeoeoe) (instructions_rooteeoeoo)

def instructions_rooteeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeoee) (instructions_rooteeoeo)

def instructions_rooteeooee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 14 13)) (.leaf (.decNZ 0 2062 2061))) (.leaf (.inc 0 1034))) (.branch (.leaf (.decNZ 5 525 520)) (.leaf (.decNZ 1 1550 1549)))) (.branch (.branch (.leaf (.inc 5 267)) (.leaf (.inc 0 1290))) (.branch (.leaf (.decNZ 5 782 781)) (.leaf (.decNZ 5 1805 1800))))) (.branch (.branch (.branch (.leaf (.inc 5 139)) (.leaf (.inc 5 1165))) (.branch (.leaf (.inc 5 651)) (.leaf (.decNZ 0 1678 1677)))) (.branch (.branch (.leaf (.inc 5 395)) (.leaf (.inc 0 1418))) (.branch (.leaf (.inc 5 907)) (.leaf (.decNZ 5 1933 1928)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 0 74)) (.leaf (.inc 4 2123))) (.leaf (.inc 5 1101))) (.branch (.leaf (.decNZ 5 590 589)) (.leaf (.decNZ 1 1614 1613)))) (.branch (.branch (.leaf (.inc 1 333)) (.leaf (.decNZ 6 1358 1357))) (.branch (.leaf (.decNZ 0 846 845)) (.leaf (.decNZ 0 1870 1869))))) (.branch (.branch (.branch (.leaf (.inc 5 203)) (.leaf (.decNZ 0 1230 1229))) (.branch (.leaf (.inc 5 715)) (.leaf (.decNZ 5 1741 1736)))) (.branch (.branch (.leaf (.decNZ 5 462 461)) (.leaf (.inc 0 1482))) (.branch (.leaf (.decNZ 0 974 973)) (.leaf (.decNZ 0 1998 1997))))))

def instructions_rooteeooeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 6 50 45)) (.leaf (.inc 0 2090))) (.leaf (.inc 1 1069))) (.branch (.leaf (.decNZ 0 558 557)) (.leaf (.inc 6 1579)))) (.branch (.branch (.leaf (.inc 1 298)) (.leaf (.decNZ 6 1330 1325))) (.branch (.leaf (.inc 1 813)) (.leaf (.decNZ 1 1838 1837))))) (.branch (.branch (.branch (.leaf (.decNZ 5 174 173)) (.leaf (.inc 5 1197))) (.branch (.leaf (.inc 1 685)) (.leaf (.decNZ 6 1710 1709)))) (.branch (.branch (.leaf (.inc 5 427)) (.leaf (.inc 1 1453))) (.branch (.leaf (.inc 1 941)) (.leaf (.inc 0 1962)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 4 107)) (.leaf (.decNZ 5 2157 2152))) (.leaf (.inc 5 1133))) (.branch (.leaf (.decNZ 1 622 621)) (.leaf (.decNZ 5 1646 1645)))) (.branch (.branch (.leaf (.inc 5 363)) (.leaf (.decNZ 6 1390 1389))) (.branch (.leaf (.inc 1 877)) (.leaf (.decNZ 0 1902 1901))))) (.branch (.branch (.branch (.leaf (.inc 5 235)) (.leaf (.decNZ 6 1262 1261))) (.branch (.leaf (.inc 1 749)) (.leaf (.decNZ 5 1774 1773)))) (.branch (.branch (.leaf (.decNZ 1 494 493)) (.leaf (.inc 1 1514))) (.branch (.leaf (.decNZ 0 1006 1005)) (.leaf (.inc 0 2026))))))

def instructions_rooteeooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeooee) (instructions_rooteeooeo)

def instructions_rooteeoooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 4 139)) (.leaf (.inc 6 2075))) (.leaf (.decNZ 5 1054 1053))) (.branch (.leaf (.inc 1 541)) (.leaf (.inc 5 1563)))) (.branch (.branch (.leaf (.inc 5 285)) (.leaf (.decNZ 5 1310 1309))) (.branch (.leaf (.decNZ 5 797 792)) (.leaf (.inc 5 1819))))) (.branch (.branch (.branch (.leaf (.decNZ 5 157 152)) (.leaf (.inc 5 1179))) (.branch (.leaf (.decNZ 0 670 669)) (.leaf (.inc 2 1691)))) (.branch (.branch (.leaf (.inc 0 410)) (.leaf (.inc 5 1435))) (.branch (.leaf (.decNZ 5 925 920)) (.leaf (.inc 5 1947)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 94 93)) (.leaf (.inc 1 2141))) (.leaf (.inc 5 1115))) (.branch (.leaf (.inc 0 602)) (.leaf (.inc 0 1626)))) (.branch (.branch (.leaf (.decNZ 0 350 349)) (.leaf (.decNZ 5 1374 1373))) (.branch (.leaf (.decNZ 5 862 861)) (.leaf (.decNZ 5 1886 1885))))) (.branch (.branch (.branch (.leaf (.inc 5 221)) (.leaf (.decNZ 5 1246 1245))) (.branch (.leaf (.decNZ 0 734 733)) (.leaf (.decNZ 0 1758 1757)))) (.branch (.branch (.leaf (.inc 1 477)) (.leaf (.decNZ 6 1506 1501))) (.branch (.leaf (.decNZ 5 990 989)) (.leaf (.inc 6 2011))))))

def instructions_rooteeoooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 58)) (.leaf (.decNZ 0 2110 2109))) (.leaf (.inc 5 1083))) (.branch (.leaf (.inc 5 567)) (.leaf (.decNZ 1 1598 1597)))) (.branch (.branch (.leaf (.decNZ 5 317 312)) (.leaf (.inc 1 1338))) (.branch (.leaf (.decNZ 5 829 824)) (.leaf (.decNZ 5 1854 1853))))) (.branch (.branch (.branch (.leaf (.decNZ 0 191 189)) (.leaf (.inc 1 1213))) (.branch (.leaf (.decNZ 5 702 701)) (.leaf (.inc 5 1723)))) (.branch (.branch (.leaf (.inc 0 442)) (.leaf (.decNZ 0 1470 1469))) (.branch (.leaf (.decNZ 5 957 952)) (.leaf (.decNZ 5 1982 1981)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 125)) (.leaf (.inc 5 2171))) (.leaf (.inc 5 1147))) (.branch (.leaf (.decNZ 0 638 637)) (.leaf (.decNZ 5 1661 1656)))) (.branch (.branch (.leaf (.inc 0 378)) (.leaf (.inc 5 1403))) (.branch (.leaf (.inc 6 891)) (.leaf (.decNZ 0 1919 1917))))) (.branch (.branch (.branch (.leaf (.inc 5 253)) (.leaf (.inc 5 1275))) (.branch (.leaf (.decNZ 0 766 765)) (.leaf (.decNZ 5 1789 1784)))) (.branch (.branch (.leaf (.inc 5 507)) (.leaf (.inc 0 1530))) (.branch (.leaf (.inc 6 1019)) (.leaf (.decNZ 5 2046 2045))))))

def instructions_rooteeooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeoooe) (instructions_rooteeoooo)

def instructions_rooteeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeooe) (instructions_rooteeooo)

def instructions_rooteeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteeoe) (instructions_rooteeoo)

def instructions_rootee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteee) (instructions_rooteeo)

def instructions_rooteoeeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 1 3 2)) (.leaf (.inc 1 2051))) (.leaf (.decNZ 6 1032 1027))) (.branch (.leaf (.inc 1 512)) (.leaf (.decNZ 2 1541 1539)))) (.branch (.branch (.leaf (.inc 0 256)) (.leaf (.decNZ 5 1283 1278))) (.branch (.leaf (.inc 4 769)) (.leaf (.decNZ 0 1796 1795))))) (.branch (.branch (.branch (.leaf (.inc 1 63)) (.leaf (.inc 5 1153))) (.branch (.leaf (.inc 5 641)) (.leaf (.decNZ 5 1668 1667)))) (.branch (.branch (.leaf (.inc 1 387)) (.leaf (.decNZ 5 1411 1406))) (.branch (.leaf (.decNZ 5 899 894)) (.leaf (.decNZ 0 1924 1923)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 4 69 27)) (.leaf (.inc 0 2112))) (.leaf (.inc 5 1089))) (.branch (.leaf (.decNZ 1 580 579)) (.leaf (.decNZ 5 1604 1603)))) (.branch (.branch (.leaf (.inc 1 323)) (.leaf (.decNZ 1 1348 1347))) (.branch (.leaf (.decNZ 5 836 835)) (.leaf (.inc 1 1859))))) (.branch (.branch (.branch (.leaf (.inc 0 192)) (.leaf (.decNZ 0 1220 1219))) (.branch (.leaf (.inc 6 705)) (.leaf (.inc 1 1728)))) (.branch (.branch (.leaf (.inc 1 451)) (.leaf (.decNZ 5 1476 1475))) (.branch (.leaf (.decNZ 5 964 963)) (.leaf (.inc 1 1987))))))

def instructions_rooteoeeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 1 36 35)) (.leaf (.decNZ 6 2088 2083))) (.leaf (.inc 1 1059))) (.branch (.leaf (.decNZ 0 549 547)) (.leaf (.inc 1 1568)))) (.branch (.branch (.leaf (.inc 1 291)) (.leaf (.inc 6 1313))) (.branch (.leaf (.decNZ 5 804 803)) (.leaf (.decNZ 5 1828 1827))))) (.branch (.branch (.branch (.leaf (.decNZ 5 164 163)) (.leaf (.inc 5 1185))) (.branch (.leaf (.decNZ 5 676 675)) (.leaf (.decNZ 1 1700 1699)))) (.branch (.branch (.leaf (.inc 1 419)) (.leaf (.decNZ 5 1443 1438))) (.branch (.leaf (.decNZ 5 932 931)) (.leaf (.decNZ 6 1960 1955)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 0 96)) (.leaf (.decNZ 0 2148 2147))) (.leaf (.inc 5 1121))) (.branch (.leaf (.decNZ 4 613 611)) (.leaf (.inc 1 1632)))) (.branch (.branch (.leaf (.decNZ 5 356 355)) (.leaf (.inc 6 1377))) (.branch (.leaf (.inc 1 867)) (.leaf (.inc 1 1891))))) (.branch (.branch (.branch (.leaf (.inc 0 224)) (.leaf (.inc 6 1249))) (.branch (.leaf (.decNZ 5 740 739)) (.leaf (.inc 2 1761)))) (.branch (.branch (.leaf (.decNZ 1 484 483)) (.leaf (.decNZ 0 1508 1507))) (.branch (.leaf (.inc 1 995)) (.leaf (.decNZ 6 2024 2019))))))

def instructions_rooteoeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteoeeee) (instructions_rooteoeeeo)

def instructions_rooteoeeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 0 16)) (.leaf (.inc 2 2065))) (.leaf (.inc 1 1040))) (.branch (.leaf (.decNZ 5 532 531)) (.leaf (.inc 5 1555)))) (.branch (.branch (.leaf (.inc 5 273)) (.leaf (.inc 1 1299))) (.branch (.leaf (.inc 1 787)) (.leaf (.inc 0 1808))))) (.branch (.branch (.branch (.leaf (.decNZ 5 147 142)) (.leaf (.inc 0 1168))) (.branch (.leaf (.inc 0 656)) (.leaf (.inc 0 1680)))) (.branch (.branch (.leaf (.decNZ 5 403 398)) (.leaf (.inc 1 1427))) (.branch (.leaf (.inc 1 912)) (.leaf (.inc 0 1936)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 0 83)) (.leaf (.inc 5 2125))) (.leaf (.inc 0 1104))) (.branch (.leaf (.inc 6 593)) (.leaf (.decNZ 6 1624 1619)))) (.branch (.branch (.leaf (.decNZ 0 340 339)) (.leaf (.inc 5 1361))) (.branch (.leaf (.inc 4 849)) (.leaf (.inc 2 1873))))) (.branch (.branch (.branch (.leaf (.inc 5 209)) (.leaf (.decNZ 5 1236 1235))) (.branch (.leaf (.inc 0 720)) (.leaf (.decNZ 5 1748 1747)))) (.branch (.branch (.leaf (.inc 6 465)) (.leaf (.inc 1 1491))) (.branch (.leaf (.inc 4 977)) (.leaf (.inc 2 2001))))))

def instructions_rooteoeeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 52 51)) (.leaf (.inc 1 2096))) (.leaf (.decNZ 0 1077 1075))) (.branch (.leaf (.inc 5 561)) (.leaf (.decNZ 5 1587 1582)))) (.branch (.branch (.leaf (.decNZ 0 308 307)) (.leaf (.decNZ 0 1332 1331))) (.branch (.leaf (.decNZ 0 821 819)) (.leaf (.inc 1 1843))))) (.branch (.branch (.branch (.leaf (.inc 5 177)) (.leaf (.inc 1 1203))) (.branch (.leaf (.decNZ 0 692 691)) (.leaf (.inc 5 1713)))) (.branch (.branch (.leaf (.decNZ 5 435 430)) (.leaf (.decNZ 0 1460 1459))) (.branch (.leaf (.decNZ 0 949 947)) (.leaf (.inc 1 1968)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 109)) (.leaf (.inc 0 2160))) (.leaf (.inc 0 1136))) (.branch (.leaf (.inc 5 627)) (.leaf (.inc 1 1651)))) (.branch (.branch (.leaf (.decNZ 5 371 366)) (.leaf (.inc 5 1393))) (.branch (.leaf (.decNZ 0 885 883)) (.leaf (.inc 5 1905))))) (.branch (.branch (.branch (.leaf (.inc 5 241)) (.leaf (.inc 5 1265))) (.branch (.leaf (.decNZ 0 756 755)) (.leaf (.inc 1 1779)))) (.branch (.branch (.leaf (.inc 5 499)) (.leaf (.inc 0 1520))) (.branch (.leaf (.inc 3 1009)) (.leaf (.inc 1 2032))))))

def instructions_rooteoeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteoeeoe) (instructions_rooteoeeoo)

def instructions_rooteoee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteoeee) (instructions_rooteoeeo)

def instructions_rooteoeoee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 9)) (.leaf (.inc 5 2057))) (.leaf (.inc 1 1035))) (.branch (.leaf (.decNZ 1 524 523)) (.leaf (.decNZ 5 1548 1547)))) (.branch (.branch (.leaf (.inc 0 264)) (.leaf (.decNZ 6 1296 1291))) (.branch (.leaf (.inc 6 777)) (.leaf (.decNZ 1 1804 1803))))) (.branch (.branch (.branch (.leaf (.inc 6 137)) (.leaf (.inc 6 1161))) (.branch (.leaf (.inc 0 648)) (.leaf (.inc 5 1673)))) (.branch (.branch (.leaf (.inc 1 392)) (.leaf (.decNZ 6 1424 1419))) (.branch (.leaf (.inc 0 904)) (.leaf (.decNZ 1 1932 1931)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 6 80 75)) (.leaf (.inc 1 2120))) (.leaf (.inc 6 1097))) (.branch (.leaf (.inc 5 585)) (.leaf (.decNZ 5 1612 1611)))) (.branch (.branch (.leaf (.decNZ 6 332 331)) (.leaf (.decNZ 5 1356 1355))) (.branch (.leaf (.inc 5 841)) (.leaf (.inc 5 1865))))) (.branch (.branch (.branch (.leaf (.inc 0 200)) (.leaf (.decNZ 5 1228 1227))) (.branch (.leaf (.inc 0 712)) (.leaf (.decNZ 1 1740 1739)))) (.branch (.branch (.leaf (.inc 1 456)) (.leaf (.decNZ 6 1488 1483))) (.branch (.leaf (.inc 5 969)) (.leaf (.inc 5 1993))))))

def instructions_rooteoeoeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 44 43)) (.leaf (.inc 1 2091))) (.leaf (.decNZ 0 1068 1067))) (.branch (.leaf (.inc 5 553)) (.leaf (.inc 5 1573)))) (.branch (.branch (.leaf (.decNZ 4 301 299)) (.leaf (.inc 1 1323))) (.branch (.leaf (.decNZ 0 812 811)) (.leaf (.decNZ 5 1836 1835))))) (.branch (.branch (.branch (.leaf (.inc 5 171)) (.leaf (.inc 6 1193))) (.branch (.leaf (.decNZ 6 684 683)) (.leaf (.decNZ 5 1708 1707)))) (.branch (.branch (.leaf (.inc 1 424)) (.leaf (.decNZ 6 1452 1451))) (.branch (.leaf (.decNZ 0 940 939)) (.leaf (.inc 1 1963)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 104)) (.leaf (.decNZ 1 2156 2155))) (.leaf (.inc 6 1129))) (.branch (.leaf (.decNZ 5 620 619)) (.leaf (.inc 6 1641)))) (.branch (.branch (.leaf (.inc 1 363)) (.leaf (.inc 1 1387))) (.branch (.leaf (.decNZ 0 876 875)) (.leaf (.inc 5 1897))))) (.branch (.branch (.branch (.leaf (.inc 0 232)) (.leaf (.inc 1 1259))) (.branch (.leaf (.decNZ 6 748 747)) (.leaf (.inc 6 1769)))) (.branch (.branch (.leaf (.decNZ 5 492 491)) (.leaf (.decNZ 0 1517 1515))) (.branch (.leaf (.inc 5 1001)) (.leaf (.inc 1 2027))))))

def instructions_rooteoeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteoeoee) (instructions_rooteoeoeo)

def instructions_rooteoeooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 2 69 27)) (.leaf (.decNZ 5 2075 2070))) (.leaf (.inc 6 1049))) (.branch (.leaf (.decNZ 0 540 539)) (.leaf (.inc 0 1560)))) (.branch (.branch (.leaf (.inc 6 281)) (.leaf (.inc 1 1304))) (.branch (.leaf (.decNZ 1 796 795)) (.leaf (.inc 0 1816))))) (.branch (.branch (.branch (.leaf (.decNZ 1 156 155)) (.leaf (.inc 0 1176))) (.branch (.leaf (.decNZ 5 668 667)) (.leaf (.inc 1 1688)))) (.branch (.branch (.leaf (.decNZ 6 416 411)) (.leaf (.inc 1 1432))) (.branch (.leaf (.decNZ 1 924 923)) (.leaf (.inc 0 1944)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 89)) (.leaf (.decNZ 5 2139 2134))) (.leaf (.inc 0 1112))) (.branch (.leaf (.inc 1 603)) (.leaf (.inc 1 1627)))) (.branch (.branch (.leaf (.decNZ 5 348 347)) (.leaf (.inc 3 1369))) (.branch (.leaf (.inc 6 857)) (.leaf (.inc 6 1881))))) (.branch (.branch (.branch (.leaf (.inc 6 217)) (.leaf (.inc 1 1243))) (.branch (.leaf (.decNZ 5 732 731)) (.leaf (.inc 5 1753)))) (.branch (.branch (.leaf (.inc 1 475)) (.leaf (.inc 1 1496))) (.branch (.leaf (.inc 6 985)) (.leaf (.decNZ 5 2011 2006))))))

def instructions_rooteoeooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 62 59)) (.leaf (.inc 5 2105))) (.leaf (.inc 0 1080))) (.branch (.leaf (.decNZ 0 572 571)) (.leaf (.decNZ 5 1596 1595)))) (.branch (.branch (.leaf (.decNZ 1 316 315)) (.leaf (.decNZ 0 1341 1339))) (.branch (.leaf (.decNZ 1 828 827)) (.leaf (.inc 6 1849))))) (.branch (.branch (.branch (.leaf (.inc 5 185)) (.leaf (.decNZ 6 1212 1211))) (.branch (.leaf (.inc 5 697)) (.leaf (.inc 0 1720)))) (.branch (.branch (.leaf (.decNZ 6 448 443)) (.leaf (.decNZ 5 1468 1467))) (.branch (.leaf (.decNZ 1 956 955)) (.leaf (.inc 6 1977)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 123 118)) (.leaf (.inc 0 2168))) (.leaf (.inc 0 1144))) (.branch (.leaf (.inc 5 633)) (.leaf (.decNZ 1 1660 1659)))) (.branch (.branch (.leaf (.decNZ 6 384 379)) (.leaf (.inc 2 1401))) (.branch (.leaf (.inc 5 885)) (.leaf (.inc 5 1913))))) (.branch (.branch (.branch (.leaf (.inc 6 249)) (.leaf (.inc 2 1273))) (.branch (.leaf (.inc 5 761)) (.leaf (.decNZ 1 1788 1787)))) (.branch (.branch (.leaf (.inc 0 504)) (.leaf (.inc 1 1531))) (.branch (.leaf (.decNZ 5 1019 1014)) (.leaf (.inc 6 2041))))))

def instructions_rooteoeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteoeooe) (instructions_rooteoeooo)

def instructions_rooteoeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteoeoe) (instructions_rooteoeoo)

def instructions_rooteoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteoee) (instructions_rooteoeo)

def instructions_rooteooeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 7 12 7)) (.leaf (.inc 1 2055))) (.leaf (.inc 5 1029))) (.branch (.leaf (.inc 5 517)) (.leaf (.inc 2 1541)))) (.branch (.branch (.leaf (.decNZ 0 264 263)) (.leaf (.inc 5 1287))) (.branch (.leaf (.decNZ 0 776 775)) (.leaf (.inc 6 1797))))) (.branch (.branch (.branch (.leaf (.decNZ 1 136 135)) (.leaf (.decNZ 1 1160 1159))) (.branch (.leaf (.inc 1 644)) (.leaf (.inc 1 1671)))) (.branch (.branch (.leaf (.inc 5 389)) (.leaf (.inc 5 1415))) (.branch (.leaf (.decNZ 6 904 903)) (.leaf (.inc 6 1925)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 4 73 71)) (.leaf (.decNZ 0 2120 2119))) (.leaf (.decNZ 1 1096 1095))) (.branch (.leaf (.inc 1 583)) (.leaf (.inc 5 1601)))) (.branch (.branch (.leaf (.inc 5 325)) (.leaf (.inc 6 1349))) (.branch (.leaf (.inc 1 839)) (.leaf (.inc 1 1863))))) (.branch (.branch (.branch (.leaf (.decNZ 0 200 199)) (.leaf (.inc 1 1220))) (.branch (.leaf (.decNZ 5 712 711)) (.leaf (.inc 5 1733)))) (.branch (.branch (.leaf (.inc 5 453)) (.leaf (.decNZ 5 1479 1474))) (.branch (.leaf (.inc 1 967)) (.leaf (.inc 1 1991))))))

def instructions_rooteooeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 6 37)) (.leaf (.inc 5 2085))) (.leaf (.inc 0 1060))) (.branch (.leaf (.decNZ 6 556 551)) (.leaf (.decNZ 5 1576 1575)))) (.branch (.branch (.leaf (.inc 5 293)) (.leaf (.decNZ 1 1320 1319))) (.branch (.leaf (.inc 0 804)) (.leaf (.inc 5 1825))))) (.branch (.branch (.branch (.leaf (.decNZ 5 167 162)) (.leaf (.decNZ 1 1192 1191))) (.branch (.leaf (.decNZ 5 679 674)) (.leaf (.inc 6 1701)))) (.branch (.branch (.leaf (.inc 5 421)) (.leaf (.inc 5 1447))) (.branch (.leaf (.inc 0 932)) (.leaf (.inc 5 1957)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 104 103)) (.leaf (.inc 6 2149))) (.leaf (.decNZ 1 1128 1127))) (.branch (.leaf (.inc 4 613)) (.leaf (.decNZ 0 1640 1639)))) (.branch (.branch (.leaf (.decNZ 5 359 354)) (.leaf (.decNZ 1 1384 1383))) (.branch (.leaf (.inc 0 868)) (.leaf (.inc 1 1895))))) (.branch (.branch (.branch (.leaf (.decNZ 0 232 231)) (.leaf (.decNZ 1 1256 1255))) (.branch (.leaf (.decNZ 5 743 738)) (.leaf (.decNZ 0 1768 1767)))) (.branch (.branch (.leaf (.inc 6 485)) (.leaf (.inc 0 1508))) (.branch (.leaf (.inc 1 999)) (.leaf (.inc 5 2021))))))

def instructions_rooteooee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteooeee) (instructions_rooteooeeo)

def instructions_rooteooeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 24 23)) (.leaf (.decNZ 5 2072 2071))) (.leaf (.decNZ 0 1048 1047))) (.branch (.leaf (.inc 0 532)) (.leaf (.decNZ 6 1560 1559)))) (.branch (.branch (.leaf (.decNZ 1 280 279)) (.leaf (.inc 5 1301))) (.branch (.leaf (.inc 5 789)) (.leaf (.decNZ 0 1816 1815))))) (.branch (.branch (.branch (.leaf (.inc 5 149)) (.leaf (.decNZ 0 1176 1175))) (.branch (.leaf (.decNZ 0 665 663)) (.leaf (.decNZ 0 1688 1687)))) (.branch (.branch (.leaf (.inc 5 407)) (.leaf (.inc 5 1429))) (.branch (.leaf (.inc 5 917)) (.leaf (.decNZ 0 1944 1943)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 87)) (.leaf (.decNZ 5 2136 2135))) (.leaf (.decNZ 0 1112 1111))) (.branch (.leaf (.decNZ 5 600 599)) (.leaf (.inc 5 1621)))) (.branch (.branch (.leaf (.inc 1 340)) (.leaf (.decNZ 3 1369 1367))) (.branch (.leaf (.decNZ 0 856 855)) (.leaf (.decNZ 0 1880 1879))))) (.branch (.branch (.branch (.leaf (.decNZ 1 216 215)) (.leaf (.decNZ 5 1239 1234))) (.branch (.leaf (.decNZ 0 729 727)) (.leaf (.inc 1 1751)))) (.branch (.branch (.leaf (.decNZ 1 472 471)) (.leaf (.inc 5 1493))) (.branch (.leaf (.decNZ 0 984 983)) (.leaf (.decNZ 5 2008 2007))))))

def instructions_rooteooeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 0 52)) (.leaf (.inc 1 2103))) (.leaf (.decNZ 6 1080 1079))) (.branch (.leaf (.inc 1 564)) (.leaf (.inc 1 1591)))) (.branch (.branch (.leaf (.inc 6 309)) (.leaf (.inc 0 1332))) (.branch (.leaf (.inc 5 821)) (.leaf (.decNZ 0 1848 1847))))) (.branch (.branch (.branch (.leaf (.inc 1 183)) (.leaf (.inc 5 1205))) (.branch (.leaf (.inc 1 692)) (.leaf (.decNZ 6 1720 1719)))) (.branch (.branch (.leaf (.inc 5 439)) (.leaf (.inc 1 1460))) (.branch (.leaf (.inc 5 949)) (.leaf (.decNZ 0 1976 1975)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 120 119)) (.leaf (.decNZ 0 2168 2167))) (.leaf (.decNZ 0 1144 1143))) (.branch (.leaf (.decNZ 6 636 631)) (.leaf (.inc 5 1653)))) (.branch (.branch (.leaf (.inc 5 375)) (.leaf (.decNZ 2 1401 1399))) (.branch (.leaf (.decNZ 5 888 887)) (.leaf (.inc 1 1911))))) (.branch (.branch (.branch (.leaf (.decNZ 1 248 247)) (.leaf (.decNZ 2 1273 1271))) (.branch (.leaf (.inc 1 759)) (.leaf (.inc 5 1781)))) (.branch (.branch (.leaf (.decNZ 6 504 503)) (.leaf (.decNZ 0 1528 1527))) (.branch (.leaf (.decNZ 5 1016 1015)) (.leaf (.decNZ 0 2040 2039))))))

def instructions_rooteooeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteooeoe) (instructions_rooteooeoo)

def instructions_rooteooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteooee) (instructions_rooteooeo)

def instructions_rooteoooee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 16 15)) (.leaf (.decNZ 2 2065 2063))) (.leaf (.inc 5 1037))) (.branch (.leaf (.inc 6 525)) (.leaf (.decNZ 5 1551 1546)))) (.branch (.branch (.leaf (.decNZ 0 273 271)) (.leaf (.inc 5 1293))) (.branch (.leaf (.decNZ 1 784 783)) (.leaf (.inc 1 1807))))) (.branch (.branch (.branch (.leaf (.decNZ 5 144 143)) (.leaf (.decNZ 5 1168 1167))) (.branch (.leaf (.decNZ 0 656 655)) (.leaf (.decNZ 6 1680 1679)))) (.branch (.branch (.leaf (.decNZ 5 400 399)) (.leaf (.inc 5 1421))) (.branch (.leaf (.decNZ 0 912 911)) (.leaf (.inc 1 1935)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 77)) (.leaf (.decNZ 5 2128 2127))) (.leaf (.decNZ 5 1104 1103))) (.branch (.leaf (.decNZ 1 592 591)) (.leaf (.decNZ 5 1615 1610)))) (.branch (.branch (.leaf (.inc 0 332)) (.leaf (.inc 1 1359))) (.branch (.leaf (.decNZ 4 849 847)) (.leaf (.decNZ 2 1873 1871))))) (.branch (.branch (.branch (.leaf (.decNZ 0 209 207)) (.leaf (.inc 5 1225))) (.branch (.leaf (.decNZ 0 720 719)) (.leaf (.inc 6 1741)))) (.branch (.branch (.leaf (.decNZ 0 464 463)) (.leaf (.inc 5 1485))) (.branch (.leaf (.decNZ 4 977 975)) (.leaf (.decNZ 2 2001 1999))))))

def instructions_rooteoooeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 0 44)) (.leaf (.inc 5 2093))) (.leaf (.inc 0 1068))) (.branch (.leaf (.inc 1 559)) (.leaf (.decNZ 5 1584 1583)))) (.branch (.branch (.leaf (.inc 4 301)) (.leaf (.inc 0 1324))) (.branch (.leaf (.inc 0 812)) (.leaf (.decNZ 5 1839 1834))))) (.branch (.branch (.branch (.leaf (.decNZ 6 180 175)) (.leaf (.decNZ 5 1200 1199))) (.branch (.leaf (.inc 0 684)) (.leaf (.inc 1 1711)))) (.branch (.branch (.leaf (.decNZ 5 432 431)) (.leaf (.inc 0 1452))) (.branch (.leaf (.inc 0 940)) (.leaf (.inc 5 1965)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 112 111)) (.leaf (.inc 1 2159))) (.leaf (.decNZ 5 1136 1135))) (.branch (.leaf (.decNZ 5 623 618)) (.leaf (.decNZ 1 1648 1647)))) (.branch (.branch (.leaf (.decNZ 5 368 367)) (.leaf (.inc 1 1391))) (.branch (.leaf (.inc 0 876)) (.leaf (.decNZ 6 1908 1903))))) (.branch (.branch (.branch (.leaf (.decNZ 0 241 239)) (.leaf (.inc 1 1263))) (.branch (.leaf (.inc 0 748)) (.leaf (.decNZ 1 1776 1775)))) (.branch (.branch (.leaf (.decNZ 5 495 490)) (.leaf (.decNZ 6 1520 1519))) (.branch (.leaf (.decNZ 3 1009 1007)) (.leaf (.inc 5 2029))))))

def instructions_rooteoooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteoooee) (instructions_rooteoooeo)

def instructions_rooteooooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 29)) (.leaf (.inc 5 2079))) (.leaf (.decNZ 1 1056 1055))) (.branch (.leaf (.inc 0 540)) (.leaf (.decNZ 0 1568 1567)))) (.branch (.branch (.leaf (.decNZ 5 288 287)) (.leaf (.decNZ 0 1312 1311))) (.branch (.leaf (.inc 6 797)) (.leaf (.decNZ 0 1825 1823))))) (.branch (.branch (.branch (.leaf (.inc 6 157)) (.leaf (.decNZ 0 1185 1183))) (.branch (.leaf (.inc 5 665)) (.leaf (.inc 5 1693)))) (.branch (.branch (.leaf (.inc 5 413)) (.leaf (.decNZ 5 1440 1439))) (.branch (.leaf (.inc 6 925)) (.leaf (.decNZ 0 1953 1951)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 6 96 95)) (.leaf (.inc 1 2143))) (.leaf (.decNZ 0 1121 1119))) (.branch (.leaf (.inc 5 605)) (.leaf (.inc 5 1629)))) (.branch (.branch (.leaf (.inc 5 345)) (.leaf (.decNZ 0 1376 1375))) (.branch (.leaf (.decNZ 1 864 863)) (.leaf (.decNZ 1 1888 1887))))) (.branch (.branch (.branch (.leaf (.decNZ 5 224 223)) (.leaf (.decNZ 0 1248 1247))) (.branch (.leaf (.inc 5 729)) (.leaf (.decNZ 2 1761 1759)))) (.branch (.branch (.leaf (.inc 5 477)) (.leaf (.inc 0 1500))) (.branch (.leaf (.decNZ 1 992 991)) (.leaf (.inc 5 2015))))))

def instructions_rooteooooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 4 63 61)) (.leaf (.decNZ 6 2112 2111))) (.leaf (.decNZ 0 1088 1087))) (.branch (.leaf (.inc 6 573)) (.leaf (.decNZ 5 1599 1594)))) (.branch (.branch (.leaf (.inc 1 319)) (.leaf (.inc 5 1341))) (.branch (.leaf (.inc 6 829)) (.leaf (.decNZ 1 1856 1855))))) (.branch (.branch (.branch (.leaf (.inc 1 188)) (.leaf (.inc 0 1212))) (.branch (.leaf (.decNZ 1 704 703)) (.leaf (.decNZ 0 1728 1727)))) (.branch (.branch (.leaf (.inc 5 445)) (.leaf (.inc 5 1465))) (.branch (.leaf (.inc 6 957)) (.leaf (.decNZ 1 1984 1983)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 28)) (.leaf (.decNZ 0 127 2175))) (.leaf (.decNZ 0 1153 1151))) (.branch (.leaf (.inc 1 639)) (.leaf (.inc 6 1661)))) (.branch (.branch (.leaf (.inc 5 381)) (.leaf (.decNZ 5 1408 1407))) (.branch (.leaf (.decNZ 5 896 895)) (.leaf (.inc 1 1916))))) (.branch (.branch (.branch (.leaf (.decNZ 5 256 255)) (.leaf (.decNZ 5 1280 1279))) (.branch (.leaf (.decNZ 4 769 767)) (.leaf (.inc 6 1789)))) (.branch (.branch (.leaf (.decNZ 0 512 511)) (.leaf (.inc 5 1533))) (.branch (.leaf (.inc 5 1023)) (.leaf (.decNZ 1 2048 2047))))))

def instructions_rooteoooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteooooe) (instructions_rooteooooo)

def instructions_rooteooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteoooe) (instructions_rooteoooo)

def instructions_rooteoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteooe) (instructions_rooteooo)

def instructions_rooteo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rooteoe) (instructions_rooteoo)

def instructions_roote : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootee) (instructions_rooteo)

def instructions_rootoeeeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 0 128)) (.leaf (.decNZ 0 2052 2050))) (.leaf (.inc 4 1024))) (.branch (.leaf (.inc 5 514)) (.leaf (.inc 6 1536)))) (.branch (.branch (.leaf (.decNZ 5 259 258)) (.leaf (.inc 5 1280))) (.branch (.leaf (.decNZ 5 771 770)) (.leaf (.inc 0 1791))))) (.branch (.branch (.branch (.leaf (.inc 6 128)) (.leaf (.decNZ 6 1155 1154))) (.branch (.leaf (.decNZ 1 643 642)) (.leaf (.inc 1 1663)))) (.branch (.branch (.leaf (.inc 6 384)) (.leaf (.inc 5 1408))) (.branch (.leaf (.inc 5 896)) (.leaf (.inc 0 1919)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 1 67 62)) (.leaf (.decNZ 5 2115 2114))) (.leaf (.decNZ 6 1091 1090))) (.branch (.leaf (.inc 0 575)) (.leaf (.decNZ 6 1607 1602)))) (.branch (.branch (.leaf (.inc 5 320)) (.leaf (.inc 0 1343))) (.branch (.leaf (.inc 1 831)) (.leaf (.decNZ 0 1860 1858))))) (.branch (.branch (.branch (.leaf (.decNZ 5 195 194)) (.leaf (.decNZ 5 1218 1213))) (.branch (.leaf (.decNZ 0 707 706)) (.leaf (.inc 5 1730)))) (.branch (.branch (.leaf (.inc 6 448)) (.leaf (.inc 1 1474))) (.branch (.leaf (.inc 1 959)) (.leaf (.decNZ 0 1988 1986))))))

def instructions_rootoeeeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 0 31)) (.leaf (.inc 2 2080))) (.leaf (.decNZ 0 1060 1058))) (.branch (.leaf (.decNZ 5 546 541)) (.leaf (.inc 5 1570)))) (.branch (.branch (.leaf (.inc 5 288)) (.leaf (.decNZ 0 1315 1314))) (.branch (.leaf (.inc 1 799)) (.leaf (.decNZ 6 1831 1826))))) (.branch (.branch (.branch (.leaf (.inc 1 162)) (.leaf (.decNZ 6 1187 1186))) (.branch (.leaf (.inc 1 674)) (.leaf (.inc 0 1695)))) (.branch (.branch (.leaf (.inc 6 416)) (.leaf (.inc 5 1440))) (.branch (.leaf (.inc 1 927)) (.leaf (.inc 1 1954)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 99 98)) (.leaf (.inc 0 2143))) (.leaf (.decNZ 6 1123 1122))) (.branch (.leaf (.inc 6 608)) (.leaf (.inc 1 1634)))) (.branch (.branch (.leaf (.inc 1 354)) (.leaf (.decNZ 0 1379 1378))) (.branch (.leaf (.decNZ 0 868 866)) (.leaf (.decNZ 0 1892 1890))))) (.branch (.branch (.branch (.leaf (.decNZ 5 227 226)) (.leaf (.decNZ 0 1251 1250))) (.branch (.leaf (.inc 1 738)) (.leaf (.decNZ 5 1763 1762)))) (.branch (.branch (.leaf (.inc 0 479)) (.leaf (.inc 5 1500))) (.branch (.leaf (.decNZ 0 996 994)) (.leaf (.inc 4 2016))))))

def instructions_rootoeeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeeeee) (instructions_rootoeeeeo)

def instructions_rootoeeeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 19 18)) (.leaf (.decNZ 5 2067 2066))) (.leaf (.inc 1 1042))) (.branch (.leaf (.inc 1 527)) (.leaf (.decNZ 2 1556 1554)))) (.branch (.branch (.leaf (.decNZ 6 275 274)) (.leaf (.inc 6 1296))) (.branch (.leaf (.decNZ 0 788 786)) (.leaf (.decNZ 5 1811 1810))))) (.branch (.branch (.branch (.leaf (.inc 5 144)) (.leaf (.decNZ 5 1171 1170))) (.branch (.leaf (.decNZ 5 659 658)) (.leaf (.decNZ 5 1683 1682)))) (.branch (.branch (.leaf (.inc 5 400)) (.leaf (.inc 6 1424))) (.branch (.leaf (.inc 5 914)) (.leaf (.decNZ 5 1939 1938)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 6 80)) (.leaf (.inc 5 2128))) (.leaf (.decNZ 5 1107 1106))) (.branch (.leaf (.decNZ 0 595 594)) (.leaf (.inc 1 1615)))) (.branch (.branch (.leaf (.decNZ 5 338 333)) (.leaf (.decNZ 1 1363 1362))) (.branch (.leaf (.decNZ 5 851 850)) (.leaf (.decNZ 5 1875 1874))))) (.branch (.branch (.branch (.leaf (.decNZ 6 211 210)) (.leaf (.inc 1 1234))) (.branch (.leaf (.decNZ 5 723 722)) (.leaf (.inc 1 1743)))) (.branch (.branch (.leaf (.decNZ 0 467 466)) (.leaf (.inc 6 1488))) (.branch (.leaf (.decNZ 5 979 978)) (.leaf (.decNZ 5 2003 2002))))))

def instructions_rootoeeeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 44)) (.leaf (.inc 1 2098))) (.leaf (.decNZ 5 1074 1069))) (.branch (.leaf (.decNZ 1 563 562)) (.leaf (.inc 5 1584)))) (.branch (.branch (.leaf (.inc 0 303)) (.leaf (.inc 5 1324))) (.branch (.leaf (.decNZ 5 818 813)) (.leaf (.inc 1 1839))))) (.branch (.branch (.branch (.leaf (.decNZ 0 179 178)) (.leaf (.inc 5 1200))) (.branch (.leaf (.decNZ 5 690 685)) (.leaf (.decNZ 1 1715 1714)))) (.branch (.branch (.leaf (.inc 5 432)) (.leaf (.decNZ 5 1458 1453))) (.branch (.leaf (.decNZ 5 946 941)) (.leaf (.inc 1 1970)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 112)) (.leaf (.decNZ 5 2163 2162))) (.leaf (.decNZ 5 1139 1138))) (.branch (.leaf (.decNZ 3 628 626)) (.leaf (.decNZ 0 1652 1650)))) (.branch (.branch (.leaf (.inc 5 368)) (.leaf (.decNZ 1 1395 1394))) (.branch (.leaf (.decNZ 5 882 877)) (.leaf (.decNZ 0 1907 1906))))) (.branch (.branch (.branch (.leaf (.decNZ 6 243 242)) (.leaf (.decNZ 1 1267 1266))) (.branch (.leaf (.decNZ 5 754 749)) (.leaf (.decNZ 0 1780 1778)))) (.branch (.branch (.leaf (.decNZ 4 500 498)) (.leaf (.decNZ 5 1523 1522))) (.branch (.leaf (.decNZ 5 1011 1010)) (.leaf (.inc 1 2034))))))

def instructions_rootoeeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeeeoe) (instructions_rootoeeeoo)

def instructions_rootoeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeeee) (instructions_rootoeeeo)

def instructions_rootoeeoee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 11 10)) (.leaf (.decNZ 1 2059 2058))) (.leaf (.inc 6 1032))) (.branch (.leaf (.inc 0 519)) (.leaf (.inc 1 1546)))) (.branch (.branch (.leaf (.decNZ 5 267 266)) (.leaf (.inc 4 1288))) (.branch (.leaf (.decNZ 0 779 778)) (.leaf (.inc 0 1799))))) (.branch (.branch (.branch (.leaf (.decNZ 0 6 138)) (.leaf (.decNZ 0 1163 1162))) (.branch (.leaf (.decNZ 5 651 650)) (.leaf (.decNZ 1 1675 1674)))) (.branch (.branch (.leaf (.inc 1 394)) (.leaf (.inc 4 1416))) (.branch (.leaf (.decNZ 5 907 906)) (.leaf (.inc 0 1927)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 4 74 73)) (.leaf (.inc 5 2122))) (.leaf (.decNZ 0 1099 1098))) (.branch (.leaf (.decNZ 6 587 586)) (.leaf (.inc 1 1610)))) (.branch (.branch (.leaf (.inc 6 328)) (.leaf (.inc 1 1351))) (.branch (.leaf (.decNZ 1 843 842)) (.leaf (.decNZ 1 1867 1866))))) (.branch (.branch (.branch (.leaf (.decNZ 5 203 202)) (.leaf (.decNZ 6 1231 1226))) (.branch (.leaf (.decNZ 5 715 714)) (.leaf (.inc 0 1735)))) (.branch (.branch (.leaf (.inc 1 458)) (.leaf (.inc 1 1479))) (.branch (.leaf (.decNZ 1 971 970)) (.leaf (.decNZ 1 1995 1994))))))

def instructions_rootoeeoeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 39)) (.leaf (.inc 6 2088))) (.leaf (.inc 5 1060))) (.branch (.leaf (.decNZ 0 555 554)) (.leaf (.inc 5 1576)))) (.branch (.branch (.leaf (.inc 6 296)) (.leaf (.decNZ 0 1324 1322))) (.branch (.leaf (.inc 5 804)) (.leaf (.inc 1 1834))))) (.branch (.branch (.branch (.leaf (.decNZ 4 172 170)) (.leaf (.decNZ 0 1195 1194))) (.branch (.leaf (.inc 1 679)) (.leaf (.inc 1 1703)))) (.branch (.branch (.leaf (.inc 1 426)) (.leaf (.inc 3 1448))) (.branch (.leaf (.inc 5 932)) (.leaf (.inc 6 1960)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 106)) (.leaf (.inc 0 2151))) (.leaf (.decNZ 0 1131 1130))) (.branch (.leaf (.inc 1 618)) (.leaf (.decNZ 0 1643 1642)))) (.branch (.branch (.leaf (.inc 1 359)) (.leaf (.decNZ 0 1388 1386))) (.branch (.leaf (.inc 5 868)) (.leaf (.decNZ 1 1899 1898))))) (.branch (.branch (.branch (.leaf (.decNZ 5 235 234)) (.leaf (.decNZ 0 1260 1258))) (.branch (.leaf (.inc 1 743)) (.leaf (.decNZ 0 1771 1770)))) (.branch (.branch (.leaf (.inc 1 490)) (.leaf (.decNZ 5 1514 1509))) (.branch (.leaf (.decNZ 1 1003 1002)) (.leaf (.inc 6 2024))))))

def instructions_rootoeeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeeoee) (instructions_rootoeeoeo)

def instructions_rootoeeooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 3 24)) (.leaf (.inc 5 2072))) (.leaf (.decNZ 0 1051 1050))) (.branch (.leaf (.inc 5 532)) (.leaf (.decNZ 5 1563 1562)))) (.branch (.branch (.leaf (.decNZ 0 283 282)) (.leaf (.inc 1 1306))) (.branch (.leaf (.inc 0 791)) (.leaf (.decNZ 5 1819 1818))))) (.branch (.branch (.branch (.leaf (.inc 0 151)) (.leaf (.decNZ 5 1179 1178))) (.branch (.leaf (.decNZ 6 671 666)) (.leaf (.inc 5 1690)))) (.branch (.branch (.leaf (.inc 2 408)) (.leaf (.inc 1 1434))) (.branch (.leaf (.inc 0 919)) (.leaf (.decNZ 5 1947 1946)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 1 91 90)) (.leaf (.inc 5 2136))) (.leaf (.decNZ 5 1115 1114))) (.branch (.leaf (.inc 5 600)) (.leaf (.inc 6 1624)))) (.branch (.branch (.leaf (.decNZ 6 351 346)) (.leaf (.decNZ 5 1371 1370))) (.branch (.leaf (.decNZ 0 859 858)) (.leaf (.decNZ 0 1883 1882))))) (.branch (.branch (.branch (.leaf (.decNZ 0 219 218)) (.leaf (.inc 1 1239))) (.branch (.leaf (.decNZ 6 735 730)) (.leaf (.decNZ 1 1755 1754)))) (.branch (.branch (.leaf (.decNZ 0 476 474)) (.leaf (.inc 1 1498))) (.branch (.leaf (.decNZ 0 987 986)) (.leaf (.inc 5 2008))))))

def instructions_rootoeeooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 58 53)) (.leaf (.decNZ 1 2107 2106))) (.leaf (.decNZ 5 1083 1082))) (.branch (.leaf (.inc 0 567)) (.leaf (.inc 1 1594)))) (.branch (.branch (.leaf (.inc 0 311)) (.leaf (.decNZ 5 1338 1333))) (.branch (.leaf (.inc 0 823)) (.leaf (.decNZ 0 1851 1850))))) (.branch (.branch (.branch (.leaf (.decNZ 1 187 186)) (.leaf (.inc 6 1208))) (.branch (.leaf (.decNZ 6 699 698)) (.leaf (.decNZ 5 1723 1722)))) (.branch (.branch (.leaf (.inc 2 440)) (.leaf (.decNZ 6 1471 1466))) (.branch (.leaf (.inc 0 951)) (.leaf (.decNZ 0 1979 1978)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 120)) (.leaf (.decNZ 5 2171 2170))) (.leaf (.decNZ 5 1147 1146))) (.branch (.leaf (.decNZ 0 635 634)) (.leaf (.inc 0 1655)))) (.branch (.branch (.leaf (.inc 3 376)) (.leaf (.decNZ 5 1403 1402))) (.branch (.leaf (.inc 5 888)) (.leaf (.decNZ 1 1915 1914))))) (.branch (.branch (.branch (.leaf (.decNZ 0 251 250)) (.leaf (.decNZ 5 1275 1274))) (.branch (.leaf (.decNZ 1 763 762)) (.leaf (.inc 0 1783)))) (.branch (.branch (.leaf (.decNZ 5 507 506)) (.leaf (.inc 5 1528))) (.branch (.leaf (.inc 5 1016)) (.leaf (.decNZ 0 2043 2042))))))

def instructions_rootoeeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeeooe) (instructions_rootoeeooo)

def instructions_rootoeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeeoe) (instructions_rootoeeoo)

def instructions_rootoee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeee) (instructions_rootoeeo)

def instructions_rootoeoeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 7 3)) (.leaf (.inc 5 2052))) (.leaf (.decNZ 0 1031 1030))) (.branch (.leaf (.decNZ 6 519 518)) (.leaf (.decNZ 5 1543 1542)))) (.branch (.branch (.leaf (.inc 5 256)) (.leaf (.decNZ 4 1288 1286))) (.branch (.leaf (.inc 0 771)) (.leaf (.decNZ 0 1799 1798))))) (.branch (.branch (.branch (.leaf (.inc 0 131)) (.leaf (.inc 0 1155))) (.branch (.leaf (.inc 1 646)) (.leaf (.inc 5 1668)))) (.branch (.branch (.leaf (.decNZ 1 391 390)) (.leaf (.decNZ 4 1416 1414))) (.branch (.leaf (.inc 1 899)) (.leaf (.decNZ 0 1927 1926)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 4 73 70)) (.leaf (.decNZ 5 2118 2113))) (.leaf (.inc 0 1091))) (.branch (.leaf (.decNZ 0 584 582)) (.leaf (.inc 5 1604)))) (.branch (.branch (.leaf (.decNZ 1 327 326)) (.leaf (.decNZ 0 1351 1350))) (.branch (.leaf (.inc 5 836)) (.leaf (.inc 5 1860))))) (.branch (.branch (.branch (.leaf (.inc 5 192)) (.leaf (.inc 5 1222))) (.branch (.leaf (.inc 1 707)) (.leaf (.decNZ 6 1735 1734)))) (.branch (.branch (.leaf (.decNZ 1 455 454)) (.leaf (.inc 5 1476))) (.branch (.leaf (.inc 5 964)) (.leaf (.inc 5 1988))))))

def instructions_rootoeoeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 39 38)) (.leaf (.decNZ 0 2087 2086))) (.leaf (.decNZ 5 1063 1062))) (.branch (.leaf (.inc 1 550)) (.leaf (.decNZ 6 1579 1574)))) (.branch (.branch (.leaf (.decNZ 1 295 294)) (.leaf (.inc 0 1315))) (.branch (.leaf (.decNZ 5 807 806)) (.leaf (.inc 5 1828))))) (.branch (.branch (.branch (.leaf (.inc 5 164)) (.leaf (.inc 0 1187))) (.branch (.leaf (.inc 5 676)) (.leaf (.decNZ 0 1703 1702)))) (.branch (.branch (.leaf (.decNZ 1 423 422)) (.leaf (.decNZ 3 1448 1446))) (.branch (.leaf (.decNZ 5 935 934)) (.leaf (.decNZ 0 1959 1958)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 102 97)) (.leaf (.decNZ 0 2151 2150))) (.leaf (.inc 0 1123))) (.branch (.leaf (.decNZ 5 615 614)) (.leaf (.inc 0 1635)))) (.branch (.branch (.leaf (.inc 5 356)) (.leaf (.inc 0 1379))) (.branch (.leaf (.decNZ 5 871 870)) (.leaf (.inc 5 1892))))) (.branch (.branch (.branch (.leaf (.inc 5 224)) (.leaf (.inc 0 1251))) (.branch (.leaf (.inc 5 740)) (.leaf (.inc 0 1763)))) (.branch (.branch (.leaf (.decNZ 0 487 486)) (.leaf (.decNZ 5 1511 1510))) (.branch (.leaf (.inc 5 996)) (.leaf (.decNZ 0 2023 2022))))))

def instructions_rootoeoee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeoeee) (instructions_rootoeoeeo)

def instructions_rootoeoeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 16)) (.leaf (.inc 1 2070))) (.leaf (.inc 0 1043))) (.branch (.leaf (.decNZ 5 535 534)) (.leaf (.inc 2 1556)))) (.branch (.branch (.leaf (.inc 0 275)) (.leaf (.decNZ 1 1303 1302))) (.branch (.leaf (.decNZ 6 791 790)) (.leaf (.inc 5 1808))))) (.branch (.branch (.branch (.leaf (.decNZ 6 151 150)) (.leaf (.inc 5 1168))) (.branch (.leaf (.decNZ 5 662 657)) (.leaf (.decNZ 5 1686 1681)))) (.branch (.branch (.leaf (.decNZ 2 408 406)) (.leaf (.decNZ 1 1431 1430))) (.branch (.leaf (.decNZ 6 919 918)) (.leaf (.inc 5 1936)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 84)) (.leaf (.inc 1 2134))) (.leaf (.inc 5 1104))) (.branch (.leaf (.inc 1 595)) (.leaf (.decNZ 0 1623 1622)))) (.branch (.branch (.leaf (.inc 5 342)) (.leaf (.inc 6 1364))) (.branch (.leaf (.inc 0 851)) (.leaf (.inc 0 1875))))) (.branch (.branch (.branch (.leaf (.inc 0 211)) (.leaf (.inc 5 1236))) (.branch (.leaf (.decNZ 5 726 721)) (.leaf (.inc 5 1748)))) (.branch (.branch (.leaf (.inc 0 467)) (.leaf (.decNZ 1 1495 1494))) (.branch (.leaf (.inc 0 979)) (.leaf (.inc 1 2006))))))

def instructions_rootoeoeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 55 54)) (.leaf (.inc 5 2100))) (.leaf (.inc 1 1078))) (.branch (.leaf (.inc 1 566)) (.leaf (.inc 1 1587)))) (.branch (.branch (.leaf (.decNZ 0 311 310)) (.leaf (.decNZ 5 1335 1334))) (.branch (.leaf (.decNZ 6 823 822)) (.leaf (.inc 0 1843))))) (.branch (.branch (.branch (.leaf (.inc 6 180)) (.leaf (.decNZ 1 1207 1206))) (.branch (.leaf (.inc 5 694)) (.leaf (.inc 6 1716)))) (.branch (.branch (.leaf (.decNZ 2 440 438)) (.leaf (.inc 5 1462))) (.branch (.leaf (.decNZ 6 951 950)) (.leaf (.inc 0 1971)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 118)) (.leaf (.inc 5 2160))) (.leaf (.inc 5 1136))) (.branch (.leaf (.inc 3 628)) (.leaf (.decNZ 6 1655 1654)))) (.branch (.branch (.leaf (.decNZ 3 376 374)) (.leaf (.inc 6 1396))) (.branch (.leaf (.decNZ 6 891 886)) (.leaf (.inc 6 1908))))) (.branch (.branch (.branch (.leaf (.inc 0 243)) (.leaf (.inc 6 1268))) (.branch (.leaf (.inc 5 756)) (.leaf (.decNZ 6 1783 1782)))) (.branch (.branch (.leaf (.inc 4 500)) (.leaf (.decNZ 5 1526 1521))) (.branch (.leaf (.inc 1 1014)) (.leaf (.inc 0 2035))))))

def instructions_rootoeoeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeoeoe) (instructions_rootoeoeoo)

def instructions_rootoeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeoee) (instructions_rootoeoeo)

def instructions_rootoeooee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 7 12)) (.leaf (.inc 6 2060))) (.leaf (.decNZ 1 1039 1038))) (.branch (.leaf (.decNZ 0 527 526)) (.leaf (.inc 5 1548)))) (.branch (.branch (.leaf (.decNZ 5 270 265)) (.leaf (.decNZ 0 1295 1294))) (.branch (.leaf (.inc 0 779)) (.leaf (.decNZ 0 1808 1806))))) (.branch (.branch (.branch (.leaf (.inc 1 142)) (.leaf (.inc 1 1163))) (.branch (.leaf (.inc 5 648)) (.leaf (.inc 6 1676)))) (.branch (.branch (.leaf (.inc 1 398)) (.leaf (.decNZ 0 1423 1422))) (.branch (.leaf (.decNZ 5 910 905)) (.leaf (.decNZ 0 1936 1934)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 79 78)) (.leaf (.decNZ 6 2131 2126))) (.leaf (.inc 1 1099))) (.branch (.leaf (.inc 0 587)) (.leaf (.inc 5 1612)))) (.branch (.branch (.leaf (.decNZ 5 335 334)) (.leaf (.inc 5 1356))) (.branch (.leaf (.inc 6 844)) (.leaf (.inc 6 1868))))) (.branch (.branch (.branch (.leaf (.decNZ 5 206 201)) (.leaf (.inc 5 1228))) (.branch (.leaf (.inc 5 712)) (.leaf (.decNZ 0 1743 1742)))) (.branch (.branch (.leaf (.inc 0 459)) (.leaf (.decNZ 0 1487 1486))) (.branch (.leaf (.inc 6 972)) (.leaf (.inc 6 1996))))))

def instructions_rootoeooeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 47 46)) (.leaf (.decNZ 1 2095 2094))) (.leaf (.decNZ 5 1071 1070))) (.branch (.leaf (.inc 6 556)) (.leaf (.inc 1 1582)))) (.branch (.branch (.leaf (.decNZ 5 303 302)) (.leaf (.decNZ 5 1327 1326))) (.branch (.leaf (.decNZ 5 815 814)) (.leaf (.inc 5 1836))))) (.branch (.branch (.branch (.leaf (.inc 4 172)) (.leaf (.inc 1 1195))) (.branch (.leaf (.decNZ 5 687 686)) (.leaf (.inc 5 1708)))) (.branch (.branch (.leaf (.inc 1 430)) (.leaf (.decNZ 5 1455 1454))) (.branch (.leaf (.decNZ 5 943 942)) (.leaf (.decNZ 1 1967 1966)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 6 115 110)) (.leaf (.decNZ 0 2160 2158))) (.leaf (.inc 1 1131))) (.branch (.leaf (.inc 5 620)) (.leaf (.inc 0 1643)))) (.branch (.branch (.leaf (.inc 1 366)) (.leaf (.inc 5 1388))) (.branch (.leaf (.decNZ 5 879 878)) (.leaf (.inc 6 1900))))) (.branch (.branch (.branch (.leaf (.decNZ 5 238 233)) (.leaf (.inc 5 1260))) (.branch (.leaf (.decNZ 5 751 750)) (.leaf (.inc 0 1771)))) (.branch (.branch (.leaf (.inc 5 492)) (.leaf (.inc 1 1518))) (.branch (.leaf (.inc 6 1004)) (.leaf (.decNZ 1 2031 2030))))))

def instructions_rootoeooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeooee) (instructions_rootoeooeo)

def instructions_rootoeoooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 6 31 30)) (.leaf (.decNZ 2 2080 2078))) (.leaf (.inc 0 1051))) (.branch (.leaf (.decNZ 5 543 542)) (.leaf (.decNZ 5 1566 1561)))) (.branch (.branch (.leaf (.inc 1 283)) (.leaf (.inc 0 1307))) (.branch (.leaf (.decNZ 0 799 798)) (.leaf (.decNZ 5 1822 1817))))) (.branch (.branch (.branch (.leaf (.decNZ 0 159 158)) (.leaf (.decNZ 5 1182 1177))) (.branch (.leaf (.inc 5 668)) (.leaf (.decNZ 6 1695 1694)))) (.branch (.branch (.leaf (.decNZ 0 415 414)) (.leaf (.inc 1 1438))) (.branch (.leaf (.decNZ 0 927 926)) (.leaf (.decNZ 5 1950 1945)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 6 92)) (.leaf (.inc 1 2139))) (.leaf (.decNZ 5 1118 1113))) (.branch (.leaf (.decNZ 1 607 606)) (.leaf (.decNZ 1 1631 1630)))) (.branch (.branch (.leaf (.inc 5 348)) (.leaf (.inc 0 1371))) (.branch (.leaf (.inc 0 859)) (.leaf (.inc 0 1883))))) (.branch (.branch (.branch (.leaf (.inc 1 219)) (.leaf (.inc 0 1243))) (.branch (.leaf (.inc 5 732)) (.leaf (.inc 6 1756)))) (.branch (.branch (.leaf (.decNZ 6 479 478)) (.leaf (.decNZ 5 1503 1502))) (.branch (.leaf (.inc 0 987)) (.leaf (.decNZ 4 2016 2014))))))

def instructions_rootoeoooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 1 67 62)) (.leaf (.inc 6 2108))) (.leaf (.decNZ 5 1086 1081))) (.branch (.leaf (.decNZ 0 575 574)) (.leaf (.inc 5 1596)))) (.branch (.branch (.leaf (.decNZ 0 320 318)) (.leaf (.decNZ 6 1343 1342))) (.branch (.leaf (.decNZ 0 831 830)) (.leaf (.inc 0 1851))))) (.branch (.branch (.branch (.leaf (.inc 1 190)) (.leaf (.decNZ 5 1215 1214))) (.branch (.leaf (.inc 0 699)) (.leaf (.decNZ 5 1726 1721)))) (.branch (.branch (.leaf (.decNZ 0 447 446)) (.leaf (.inc 5 1468))) (.branch (.leaf (.decNZ 0 959 958)) (.leaf (.inc 0 1979)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 123)) (.leaf (.decNZ 5 2174 2169))) (.leaf (.decNZ 5 1150 1145))) (.branch (.leaf (.inc 6 636)) (.leaf (.decNZ 0 1663 1662)))) (.branch (.branch (.leaf (.decNZ 0 383 382)) (.leaf (.inc 1 1406))) (.branch (.leaf (.inc 1 894)) (.leaf (.inc 1 1918))))) (.branch (.branch (.branch (.leaf (.inc 1 251)) (.leaf (.inc 1 1278))) (.branch (.leaf (.inc 6 764)) (.leaf (.decNZ 0 1791 1790)))) (.branch (.branch (.leaf (.decNZ 5 510 505)) (.leaf (.decNZ 1 1535 1534))) (.branch (.leaf (.decNZ 4 1024 1022)) (.leaf (.inc 0 2043))))))

def instructions_rootoeooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeoooe) (instructions_rootoeoooo)

def instructions_rootoeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeooe) (instructions_rootoeooo)

def instructions_rootoeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoeoe) (instructions_rootoeoo)

def instructions_rootoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoee) (instructions_rootoeo)

def instructions_rootooeeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 4)) (.leaf (.inc 1 2049))) (.leaf (.decNZ 5 1029 1028))) (.branch (.leaf (.decNZ 5 517 516)) (.leaf (.inc 5 1540)))) (.branch (.branch (.leaf (.decNZ 0 261 260)) (.leaf (.decNZ 0 1285 1284))) (.branch (.leaf (.decNZ 6 777 772)) (.leaf (.inc 5 1794))))) (.branch (.branch (.branch (.leaf (.inc 1 132)) (.leaf (.inc 1 1156))) (.branch (.leaf (.decNZ 5 644 639)) (.leaf (.inc 2 1666)))) (.branch (.branch (.leaf (.decNZ 5 389 388)) (.leaf (.decNZ 0 1413 1412))) (.branch (.leaf (.decNZ 0 902 900)) (.leaf (.inc 5 1922)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 3 66 68)) (.leaf (.decNZ 1 2117 2116))) (.leaf (.inc 1 1092))) (.branch (.leaf (.inc 5 578)) (.leaf (.inc 0 1601)))) (.branch (.branch (.leaf (.decNZ 5 325 324)) (.leaf (.inc 5 1346))) (.branch (.leaf (.inc 2 834)) (.leaf (.inc 1 1857))))) (.branch (.branch (.branch (.leaf (.decNZ 0 197 196)) (.leaf (.inc 6 1218))) (.branch (.leaf (.decNZ 3 710 708)) (.leaf (.decNZ 5 1733 1732)))) (.branch (.branch (.leaf (.decNZ 5 453 452)) (.leaf (.inc 0 1473))) (.branch (.leaf (.inc 2 962)) (.leaf (.inc 1 1985))))))

def instructions_rootooeeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 34)) (.leaf (.decNZ 5 2085 2084))) (.leaf (.inc 1 1057))) (.branch (.leaf (.inc 1 548)) (.leaf (.decNZ 5 1573 1572)))) (.branch (.branch (.leaf (.decNZ 5 293 292)) (.leaf (.inc 1 1316))) (.branch (.leaf (.inc 3 802)) (.leaf (.inc 0 1825))))) (.branch (.branch (.branch (.leaf (.inc 0 161)) (.leaf (.inc 1 1188))) (.branch (.leaf (.inc 0 673)) (.leaf (.inc 5 1698)))) (.branch (.branch (.leaf (.decNZ 5 421 420)) (.leaf (.decNZ 0 1445 1444))) (.branch (.leaf (.inc 3 930)) (.leaf (.decNZ 5 1957 1956)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 1 101 100)) (.leaf (.inc 5 2146))) (.leaf (.inc 1 1124))) (.branch (.leaf (.inc 5 612)) (.leaf (.decNZ 6 1641 1636)))) (.branch (.branch (.leaf (.inc 0 353)) (.leaf (.inc 1 1380))) (.branch (.leaf (.inc 1 865)) (.leaf (.inc 1 1889))))) (.branch (.branch (.branch (.leaf (.decNZ 0 229 228)) (.leaf (.inc 1 1252))) (.branch (.leaf (.inc 0 737)) (.leaf (.decNZ 6 1769 1764)))) (.branch (.branch (.leaf (.inc 5 482)) (.leaf (.inc 6 1506))) (.branch (.leaf (.inc 1 993)) (.leaf (.decNZ 5 2021 2020))))))

def instructions_rootooeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootooeeee) (instructions_rootooeeeo)

def instructions_rootooeeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 21 20)) (.leaf (.decNZ 6 2069 2068))) (.leaf (.decNZ 6 1049 1044))) (.branch (.leaf (.inc 3 530)) (.leaf (.inc 1 1553)))) (.branch (.branch (.leaf (.inc 1 276)) (.leaf (.decNZ 5 1301 1300))) (.branch (.leaf (.inc 1 785)) (.leaf (.decNZ 0 1813 1812))))) (.branch (.branch (.branch (.leaf (.decNZ 0 149 148)) (.leaf (.decNZ 0 1173 1172))) (.branch (.leaf (.decNZ 1 661 660)) (.leaf (.decNZ 1 1685 1684)))) (.branch (.branch (.leaf (.decNZ 0 405 404)) (.leaf (.decNZ 5 1429 1428))) (.branch (.leaf (.decNZ 5 917 916)) (.leaf (.decNZ 0 1941 1940)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 4 82)) (.leaf (.decNZ 0 2133 2132))) (.leaf (.decNZ 0 1109 1108))) (.branch (.leaf (.decNZ 3 598 596)) (.leaf (.decNZ 5 1621 1620)))) (.branch (.branch (.leaf (.inc 6 338)) (.leaf (.decNZ 5 1364 1359))) (.branch (.leaf (.decNZ 6 857 852)) (.leaf (.decNZ 6 1881 1876))))) (.branch (.branch (.branch (.leaf (.inc 1 212)) (.leaf (.inc 0 1233))) (.branch (.leaf (.decNZ 1 725 724)) (.leaf (.inc 2 1746)))) (.branch (.branch (.leaf (.inc 1 468)) (.leaf (.decNZ 5 1493 1492))) (.branch (.leaf (.decNZ 6 985 980)) (.leaf (.decNZ 6 2005 2004))))))

def instructions_rootooeeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 6 50)) (.leaf (.inc 1 2100))) (.leaf (.inc 1 1076))) (.branch (.leaf (.decNZ 5 564 559)) (.leaf (.decNZ 0 1590 1588)))) (.branch (.branch (.leaf (.inc 5 306)) (.leaf (.inc 6 1330))) (.branch (.leaf (.inc 1 820)) (.leaf (.decNZ 6 1849 1844))))) (.branch (.branch (.branch (.leaf (.inc 5 174)) (.leaf (.decNZ 5 1205 1204))) (.branch (.leaf (.inc 6 690)) (.leaf (.decNZ 5 1716 1711)))) (.branch (.branch (.leaf (.decNZ 0 437 436)) (.leaf (.inc 6 1458))) (.branch (.leaf (.inc 1 948)) (.leaf (.decNZ 6 1977 1972)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 117 116)) (.leaf (.decNZ 0 2165 2164))) (.leaf (.decNZ 0 1141 1140))) (.branch (.leaf (.inc 1 625)) (.leaf (.inc 1 1649)))) (.branch (.branch (.leaf (.decNZ 0 373 372)) (.leaf (.decNZ 5 1396 1391))) (.branch (.leaf (.inc 1 884)) (.leaf (.inc 5 1902))))) (.branch (.branch (.branch (.leaf (.inc 1 244)) (.leaf (.decNZ 5 1268 1263))) (.branch (.leaf (.inc 6 754)) (.leaf (.inc 1 1777)))) (.branch (.branch (.leaf (.inc 1 497)) (.leaf (.decNZ 1 1525 1524))) (.branch (.leaf (.decNZ 6 1013 1012)) (.leaf (.decNZ 6 2041 2036))))))

def instructions_rootooeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootooeeoe) (instructions_rootooeeoo)

def instructions_rootooee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootooeee) (instructions_rootooeeo)

def instructions_rootooeoee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 6)) (.leaf (.decNZ 5 2060 2055))) (.leaf (.decNZ 5 1037 1036))) (.branch (.leaf (.inc 5 522)) (.leaf (.inc 0 1545)))) (.branch (.branch (.leaf (.decNZ 1 269 268)) (.leaf (.decNZ 5 1293 1292))) (.branch (.leaf (.inc 1 780)) (.leaf (.inc 5 1802))))) (.branch (.branch (.branch (.leaf (.decNZ 6 141 140)) (.leaf (.decNZ 4 1166 1164))) (.branch (.leaf (.decNZ 0 653 652)) (.leaf (.decNZ 5 1676 1671)))) (.branch (.branch (.leaf (.decNZ 6 397 396)) (.leaf (.decNZ 5 1421 1420))) (.branch (.leaf (.decNZ 1 909 908)) (.leaf (.inc 5 1930)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 77 76)) (.leaf (.decNZ 5 2125 2124))) (.leaf (.decNZ 3 1102 1100))) (.branch (.leaf (.inc 1 588)) (.leaf (.inc 0 1609)))) (.branch (.branch (.leaf (.inc 5 330)) (.leaf (.inc 2 1354))) (.branch (.leaf (.decNZ 5 844 839)) (.leaf (.decNZ 5 1868 1863))))) (.branch (.branch (.branch (.leaf (.decNZ 1 205 204)) (.leaf (.inc 0 1225))) (.branch (.leaf (.decNZ 0 717 716)) (.leaf (.inc 5 1738)))) (.branch (.branch (.leaf (.decNZ 6 465 460)) (.leaf (.decNZ 5 1485 1484))) (.branch (.leaf (.decNZ 5 972 967)) (.leaf (.decNZ 5 1996 1991))))))

def instructions_rootooeoeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 3 42)) (.leaf (.decNZ 5 2093 2092))) (.leaf (.inc 6 1066))) (.branch (.leaf (.inc 5 550)) (.leaf (.decNZ 0 1581 1580)))) (.branch (.branch (.leaf (.inc 5 300)) (.leaf (.inc 1 1321))) (.branch (.leaf (.inc 6 810)) (.leaf (.inc 0 1833))))) (.branch (.branch (.branch (.leaf (.inc 1 169)) (.leaf (.decNZ 3 1198 1196))) (.branch (.leaf (.inc 5 682)) (.leaf (.inc 2 1706)))) (.branch (.branch (.leaf (.decNZ 6 429 428)) (.leaf (.inc 5 1450))) (.branch (.leaf (.inc 6 938)) (.leaf (.decNZ 5 1965 1964)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 109 108)) (.leaf (.inc 5 2154))) (.leaf (.decNZ 2 1134 1132))) (.branch (.leaf (.inc 0 617)) (.leaf (.inc 1 1644)))) (.branch (.branch (.leaf (.decNZ 6 365 364)) (.leaf (.inc 1 1385))) (.branch (.leaf (.inc 6 874)) (.leaf (.decNZ 5 1900 1895))))) (.branch (.branch (.branch (.leaf (.decNZ 1 237 236)) (.leaf (.inc 1 1257))) (.branch (.leaf (.inc 5 746)) (.leaf (.inc 1 1772)))) (.branch (.branch (.leaf (.inc 0 489)) (.leaf (.inc 1 1516))) (.branch (.leaf (.decNZ 5 1004 999)) (.leaf (.decNZ 5 2029 2028))))))

def instructions_rootooeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootooeoee) (instructions_rootooeoeo)

def instructions_rootooeooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 2 29 84)) (.leaf (.decNZ 0 2077 2076))) (.leaf (.inc 1 1052))) (.branch (.leaf (.inc 6 538)) (.leaf (.decNZ 1 1565 1564)))) (.branch (.branch (.leaf (.decNZ 3 286 284)) (.leaf (.decNZ 6 1313 1308))) (.branch (.leaf (.inc 5 794)) (.leaf (.decNZ 1 1821 1820))))) (.branch (.branch (.branch (.leaf (.inc 5 154)) (.leaf (.decNZ 1 1181 1180))) (.branch (.leaf (.inc 0 665)) (.leaf (.decNZ 5 1693 1692)))) (.branch (.branch (.leaf (.decNZ 5 413 412)) (.leaf (.decNZ 6 1437 1436))) (.branch (.leaf (.inc 5 922)) (.leaf (.decNZ 1 1949 1948)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 92 87)) (.leaf (.decNZ 0 2142 2140))) (.leaf (.decNZ 1 1117 1116))) (.branch (.leaf (.decNZ 5 605 604)) (.leaf (.decNZ 5 1629 1628)))) (.branch (.branch (.leaf (.inc 0 345)) (.leaf (.decNZ 6 1377 1372))) (.branch (.leaf (.inc 1 860)) (.leaf (.inc 1 1884))))) (.branch (.branch (.branch (.leaf (.decNZ 2 222 220)) (.leaf (.decNZ 6 1249 1244))) (.branch (.leaf (.inc 0 729)) (.leaf (.decNZ 5 1756 1751)))) (.branch (.branch (.leaf (.inc 1 473)) (.leaf (.inc 1 1500))) (.branch (.leaf (.inc 1 988)) (.leaf (.decNZ 0 2013 2012))))))

def instructions_rootooeooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 60)) (.leaf (.decNZ 5 2108 2103))) (.leaf (.decNZ 1 1085 1084))) (.branch (.leaf (.inc 5 570)) (.leaf (.inc 0 1593)))) (.branch (.branch (.leaf (.inc 5 314)) (.leaf (.inc 1 1340))) (.branch (.leaf (.inc 5 826)) (.leaf (.inc 1 1852))))) (.branch (.branch (.branch (.leaf (.decNZ 5 188 183)) (.leaf (.inc 5 1210))) (.branch (.leaf (.inc 1 700)) (.leaf (.decNZ 1 1725 1724)))) (.branch (.branch (.leaf (.decNZ 5 445 444)) (.leaf (.inc 0 1465))) (.branch (.leaf (.inc 5 954)) (.leaf (.inc 1 1980)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 126 124)) (.leaf (.decNZ 1 2173 2172))) (.leaf (.decNZ 1 1149 1148))) (.branch (.leaf (.inc 5 630)) (.leaf (.inc 5 1658)))) (.branch (.branch (.leaf (.decNZ 5 381 380)) (.leaf (.decNZ 6 1405 1404))) (.branch (.leaf (.decNZ 0 893 892)) (.leaf (.decNZ 5 1916 1911))))) (.branch (.branch (.branch (.leaf (.decNZ 4 254 252)) (.leaf (.decNZ 6 1277 1276))) (.branch (.leaf (.decNZ 5 764 759)) (.leaf (.inc 5 1786)))) (.branch (.branch (.leaf (.decNZ 1 509 508)) (.leaf (.decNZ 5 1533 1532))) (.branch (.leaf (.decNZ 0 1021 1020)) (.leaf (.inc 1 2044))))))

def instructions_rootooeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootooeooe) (instructions_rootooeooo)

def instructions_rootooeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootooeoe) (instructions_rootooeoo)

def instructions_rootooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootooee) (instructions_rootooeo)

def instructions_rootoooeee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 9 8)) (.leaf (.decNZ 5 2057 2056))) (.leaf (.inc 5 1026))) (.branch (.leaf (.inc 1 520)) (.leaf (.decNZ 6 1545 1544)))) (.branch (.branch (.leaf (.inc 6 262)) (.leaf (.inc 1 1285))) (.branch (.leaf (.inc 5 774)) (.leaf (.inc 1 1800))))) (.branch (.branch (.branch (.leaf (.inc 5 134)) (.leaf (.inc 5 1158))) (.branch (.leaf (.inc 1 648)) (.leaf (.decNZ 5 1673 1672)))) (.branch (.branch (.leaf (.decNZ 5 392 387)) (.leaf (.inc 1 1413))) (.branch (.leaf (.inc 5 902)) (.leaf (.inc 1 1928)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 4 72 73)) (.leaf (.inc 6 2118))) (.leaf (.inc 5 1094))) (.branch (.leaf (.inc 1 581)) (.leaf (.decNZ 0 1609 1608)))) (.branch (.branch (.leaf (.decNZ 5 328 323)) (.leaf (.decNZ 2 1354 1352))) (.branch (.leaf (.decNZ 5 841 840)) (.leaf (.decNZ 5 1865 1864))))) (.branch (.branch (.branch (.leaf (.inc 6 198)) (.leaf (.decNZ 5 1225 1224))) (.branch (.leaf (.inc 3 710)) (.leaf (.inc 1 1736)))) (.branch (.branch (.leaf (.decNZ 5 456 451)) (.leaf (.decNZ 0 1482 1480))) (.branch (.leaf (.decNZ 5 969 968)) (.leaf (.decNZ 5 1993 1992))))))

def instructions_rootoooeeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 3 42 40)) (.leaf (.inc 5 2082))) (.leaf (.decNZ 0 1065 1064))) (.branch (.leaf (.decNZ 5 553 552)) (.leaf (.inc 0 1573)))) (.branch (.branch (.leaf (.decNZ 5 296 291)) (.leaf (.inc 5 1318))) (.branch (.leaf (.decNZ 0 809 808)) (.leaf (.decNZ 0 1833 1832))))) (.branch (.branch (.branch (.leaf (.decNZ 0 169 168)) (.leaf (.inc 5 1190))) (.branch (.leaf (.decNZ 0 682 680)) (.leaf (.decNZ 2 1706 1704)))) (.branch (.branch (.leaf (.decNZ 5 424 419)) (.leaf (.inc 1 1445))) (.branch (.leaf (.decNZ 0 937 936)) (.leaf (.inc 5 1954)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 6 102)) (.leaf (.inc 1 2152))) (.leaf (.inc 5 1126))) (.branch (.leaf (.decNZ 6 617 616)) (.leaf (.inc 5 1638)))) (.branch (.branch (.leaf (.decNZ 0 362 360)) (.leaf (.inc 5 1382))) (.branch (.leaf (.decNZ 0 873 872)) (.leaf (.decNZ 5 1897 1896))))) (.branch (.branch (.branch (.leaf (.inc 6 230)) (.leaf (.inc 5 1254))) (.branch (.leaf (.decNZ 0 746 744)) (.leaf (.inc 5 1766)))) (.branch (.branch (.leaf (.decNZ 6 489 488)) (.leaf (.decNZ 1 1513 1512))) (.branch (.leaf (.decNZ 5 1001 1000)) (.leaf (.inc 5 2018))))))

def instructions_rootoooee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoooeee) (instructions_rootoooeeo)

def instructions_rootoooeoe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 7 22)) (.leaf (.inc 0 2069))) (.leaf (.inc 5 1046))) (.branch (.leaf (.decNZ 0 537 536)) (.leaf (.inc 5 1558)))) (.branch (.branch (.leaf (.inc 5 278)) (.leaf (.decNZ 5 1304 1299))) (.branch (.leaf (.inc 1 792)) (.leaf (.inc 6 1814))))) (.branch (.branch (.branch (.leaf (.inc 1 152)) (.leaf (.inc 6 1174))) (.branch (.leaf (.inc 1 664)) (.leaf (.inc 6 1686)))) (.branch (.branch (.leaf (.inc 1 405)) (.leaf (.decNZ 5 1432 1427))) (.branch (.leaf (.inc 1 920)) (.leaf (.inc 6 1942)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 5 89 88)) (.leaf (.inc 0 2133))) (.leaf (.inc 6 1110))) (.branch (.leaf (.inc 3 598)) (.leaf (.inc 5 1618)))) (.branch (.branch (.leaf (.decNZ 5 345 344)) (.leaf (.inc 5 1368))) (.branch (.leaf (.inc 5 854)) (.leaf (.inc 5 1878))))) (.branch (.branch (.branch (.leaf (.inc 5 214)) (.leaf (.decNZ 0 1242 1240))) (.branch (.leaf (.inc 1 728)) (.leaf (.decNZ 5 1753 1752)))) (.branch (.branch (.leaf (.inc 5 470)) (.leaf (.decNZ 5 1496 1491))) (.branch (.leaf (.inc 5 982)) (.leaf (.inc 0 2005))))))

def instructions_rootoooeoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 1 57 56)) (.leaf (.decNZ 5 2105 2104))) (.leaf (.inc 5 1078))) (.branch (.leaf (.decNZ 6 573 568)) (.leaf (.decNZ 6 1593 1592)))) (.branch (.branch (.leaf (.inc 1 312)) (.leaf (.decNZ 1 1337 1336))) (.branch (.leaf (.inc 1 824)) (.leaf (.inc 5 1846))))) (.branch (.branch (.branch (.leaf (.decNZ 5 185 184)) (.leaf (.decNZ 5 1208 1203))) (.branch (.leaf (.decNZ 5 697 696)) (.leaf (.inc 5 1718)))) (.branch (.branch (.leaf (.inc 1 437)) (.leaf (.decNZ 5 1465 1464))) (.branch (.leaf (.inc 1 952)) (.leaf (.inc 5 1974)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 0 117)) (.leaf (.inc 6 2166))) (.leaf (.inc 6 1142))) (.branch (.leaf (.decNZ 5 633 632)) (.leaf (.inc 1 1656)))) (.branch (.branch (.leaf (.inc 1 373)) (.leaf (.inc 5 1400))) (.branch (.leaf (.inc 0 885)) (.leaf (.decNZ 5 1913 1912))))) (.branch (.branch (.branch (.leaf (.inc 5 246)) (.leaf (.inc 5 1272))) (.branch (.leaf (.decNZ 5 761 760)) (.leaf (.inc 1 1784)))) (.branch (.branch (.leaf (.inc 5 502)) (.leaf (.inc 6 1526))) (.branch (.leaf (.inc 0 1013)) (.leaf (.inc 5 2038))))))

def instructions_rootoooeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoooeoe) (instructions_rootoooeoo)

def instructions_rootoooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoooee) (instructions_rootoooeo)

def instructions_rootooooee : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 2 14)) (.leaf (.inc 5 2064))) (.leaf (.decNZ 5 1040 1035))) (.branch (.leaf (.decNZ 3 530 528)) (.leaf (.decNZ 0 1553 1552)))) (.branch (.branch (.leaf (.inc 1 272)) (.leaf (.inc 5 1290))) (.branch (.leaf (.inc 5 782)) (.leaf (.inc 1 1805))))) (.branch (.branch (.branch (.leaf (.inc 0 141)) (.leaf (.inc 4 1166))) (.branch (.leaf (.inc 6 654)) (.leaf (.inc 5 1678)))) (.branch (.branch (.leaf (.inc 0 397)) (.leaf (.inc 5 1418))) (.branch (.leaf (.inc 6 910)) (.leaf (.inc 1 1933)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 74)) (.leaf (.inc 0 2125))) (.leaf (.inc 3 1102))) (.branch (.leaf (.inc 5 590)) (.leaf (.decNZ 0 1618 1616)))) (.branch (.branch (.leaf (.decNZ 1 337 336)) (.leaf (.decNZ 5 1361 1360))) (.branch (.leaf (.inc 5 848)) (.leaf (.inc 5 1872))))) (.branch (.branch (.branch (.leaf (.inc 1 208)) (.leaf (.decNZ 0 1233 1232))) (.branch (.leaf (.inc 6 718)) (.leaf (.decNZ 2 1746 1744)))) (.branch (.branch (.leaf (.inc 5 462)) (.leaf (.inc 5 1482))) (.branch (.leaf (.inc 5 976)) (.leaf (.inc 5 2000))))))

def instructions_rootooooeo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 0 49 48)) (.leaf (.decNZ 5 2096 2091))) (.leaf (.decNZ 1 1073 1072))) (.branch (.leaf (.decNZ 5 561 560)) (.leaf (.inc 0 1581)))) (.branch (.branch (.leaf (.decNZ 6 309 304)) (.leaf (.decNZ 0 1329 1328))) (.branch (.leaf (.decNZ 1 817 816)) (.leaf (.decNZ 0 1842 1840))))) (.branch (.branch (.branch (.leaf (.decNZ 5 177 176)) (.leaf (.inc 3 1198))) (.branch (.leaf (.decNZ 1 689 688)) (.leaf (.decNZ 5 1713 1712)))) (.branch (.branch (.leaf (.inc 0 429)) (.leaf (.decNZ 1 1457 1456))) (.branch (.leaf (.decNZ 1 945 944)) (.leaf (.decNZ 5 1968 1963)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 0 109)) (.leaf (.inc 1 2157))) (.leaf (.inc 2 1134))) (.branch (.leaf (.decNZ 0 625 624)) (.leaf (.inc 5 1646)))) (.branch (.branch (.leaf (.inc 0 365)) (.leaf (.decNZ 5 1393 1392))) (.branch (.leaf (.decNZ 1 881 880)) (.leaf (.decNZ 5 1905 1904))))) (.branch (.branch (.branch (.leaf (.inc 1 240)) (.leaf (.decNZ 5 1265 1264))) (.branch (.leaf (.decNZ 1 753 752)) (.leaf (.inc 5 1774)))) (.branch (.branch (.leaf (.decNZ 0 497 496)) (.leaf (.inc 5 1518))) (.branch (.leaf (.inc 5 1008)) (.leaf (.decNZ 5 2032 2027))))))

def instructions_rootooooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootooooee) (instructions_rootooooeo)

def instructions_rootoooooe : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 1 32)) (.leaf (.inc 1 2077))) (.leaf (.inc 5 1054))) (.branch (.leaf (.decNZ 1 545 544)) (.leaf (.inc 6 1566)))) (.branch (.branch (.leaf (.inc 3 286)) (.leaf (.inc 5 1310))) (.branch (.leaf (.decNZ 3 802 800)) (.leaf (.inc 1 1824))))) (.branch (.branch (.branch (.leaf (.decNZ 6 161 160)) (.leaf (.inc 1 1184))) (.branch (.leaf (.decNZ 0 673 672)) (.leaf (.inc 1 1696)))) (.branch (.branch (.leaf (.inc 5 410)) (.leaf (.inc 0 1437))) (.branch (.leaf (.decNZ 3 930 928)) (.leaf (.inc 1 1952)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.inc 5 94)) (.leaf (.decNZ 6 2149 2144))) (.leaf (.inc 1 1120))) (.branch (.leaf (.decNZ 5 608 603)) (.leaf (.decNZ 5 1632 1627)))) (.branch (.branch (.leaf (.decNZ 0 353 352)) (.leaf (.inc 5 1374))) (.branch (.leaf (.inc 5 862)) (.leaf (.inc 5 1886))))) (.branch (.branch (.branch (.leaf (.inc 2 222)) (.leaf (.inc 5 1246))) (.branch (.leaf (.decNZ 0 737 736)) (.leaf (.inc 5 1760)))) (.branch (.branch (.leaf (.inc 1 480)) (.leaf (.decNZ 0 1505 1504))) (.branch (.leaf (.inc 5 990)) (.leaf (.inc 1 2013))))))

def instructions_rootoooooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 3 65 64)) (.leaf (.inc 5 2110))) (.leaf (.inc 6 1086))) (.branch (.leaf (.inc 1 576)) (.leaf (.decNZ 0 1601 1600)))) (.branch (.branch (.leaf (.inc 1 317)) (.leaf (.inc 1 1344))) (.branch (.leaf (.decNZ 2 834 832)) (.leaf (.inc 5 1854))))) (.branch (.branch (.branch (.leaf (.inc 1 192)) (.leaf (.decNZ 1 1217 1216))) (.branch (.leaf (.inc 5 702)) (.leaf (.inc 6 1726)))) (.branch (.branch (.leaf (.inc 5 442)) (.leaf (.decNZ 0 1473 1472))) (.branch (.leaf (.decNZ 2 962 960)) (.leaf (.inc 5 1982)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (.decNZ 2 29 28)) (.leaf (.inc 1 2176))) (.leaf (.inc 1 1152))) (.branch (.leaf (.decNZ 5 641 640)) (.leaf (.decNZ 2 1666 1664)))) (.branch (.branch (.leaf (.inc 5 378)) (.leaf (.inc 0 1405))) (.branch (.leaf (.inc 0 893)) (.leaf (.decNZ 6 1925 1920))))) (.branch (.branch (.branch (.leaf (.inc 4 254)) (.leaf (.inc 0 1277))) (.branch (.leaf (.inc 5 768)) (.leaf (.decNZ 6 1797 1792)))) (.branch (.branch (.leaf (.inc 6 510)) (.leaf (.decNZ 5 1536 1531))) (.branch (.leaf (.inc 1 1021)) (.leaf (.inc 5 2046))))))

def instructions_rootooooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoooooe) (instructions_rootoooooo)

def instructions_rootoooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootooooe) (instructions_rootooooo)

def instructions_rootooo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoooe) (instructions_rootoooo)

def instructions_rootoo : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootooe) (instructions_rootooo)

def instructions_rooto : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_rootoe) (instructions_rootoo)

def instructions_root : OpenTuring.Encoding.LookupTree (Instruction Register Label) :=
  .branch (instructions_roote) (instructions_rooto)

def instructions : OpenTuring.Encoding.LookupTree (Instruction Register Label) := instructions_root

def program : Program Register Label := fun pc => instructions.get pc.val

def coldEntry : Label := 94
def terminal : Label := 72

def supportMasks_rooteeeeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (218)) (.leaf (253))) (.leaf (254))) (.branch (.leaf (254)) (.leaf (221)))) (.branch (.branch (.leaf (255)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (253))))) (.branch (.branch (.branch (.branch (.leaf (219)) (.leaf (223))) (.leaf (223))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (255)) (.leaf (191))) (.leaf (255))))) (.branch (.branch (.branch (.branch (.branch (.leaf (202)) (.leaf (191))) (.leaf (220))) (.branch (.leaf (255)) (.leaf (221)))) (.branch (.branch (.leaf (254)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (191))) (.branch (.leaf (189)) (.leaf (254)))) (.branch (.leaf (255)) (.branch (.leaf (254)) (.leaf (253))))))

def supportMasks_rooteeeeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (187)) (.leaf (254))) (.leaf (253))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.leaf (254)) (.branch (.leaf (254)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (252)) (.leaf (223))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (255)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (223)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.leaf (223))) (.branch (.leaf (221)) (.leaf (223)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (253)))) (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (253)) (.leaf (254))))))

def supportMasks_rooteeeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeeeee) (supportMasks_rooteeeeeo)

def supportMasks_rooteeeeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (223))) (.branch (.leaf (254)) (.leaf (221)))) (.branch (.branch (.leaf (223)) (.leaf (255))) (.branch (.leaf (253)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (235)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (189)) (.leaf (223)))) (.branch (.leaf (191)) (.leaf (254)))) (.branch (.branch (.branch (.leaf (223)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (254)))))

def supportMasks_rooteeeeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (223))) (.leaf (255))) (.leaf (255))) (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (191))) (.branch (.leaf (191)) (.branch (.leaf (255)) (.leaf (223)))))) (.branch (.branch (.branch (.leaf (255)) (.branch (.leaf (221)) (.leaf (253)))) (.branch (.leaf (191)) (.branch (.leaf (255)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (223)) (.leaf (191))) (.branch (.leaf (191)) (.leaf (253)))) (.branch (.branch (.leaf (221)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (223))))))

def supportMasks_rooteeeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeeeoe) (supportMasks_rooteeeeoo)

def supportMasks_rooteeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeeee) (supportMasks_rooteeeeo)

def supportMasks_rooteeeoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (191))) (.leaf (255))) (.branch (.leaf (191)) (.leaf (254)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (254)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (169)) (.leaf (189))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (223)) (.leaf (254))) (.branch (.leaf (191)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (202)) (.leaf (254))) (.leaf (189))) (.branch (.leaf (222)) (.leaf (253)))) (.branch (.branch (.leaf (221)) (.leaf (254))) (.leaf (191)))) (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.leaf (223)) (.leaf (191)))))

def supportMasks_rooteeeoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (250)) (.leaf (255))) (.leaf (255))) (.leaf (255))) (.branch (.branch (.leaf (221)) (.leaf (253))) (.leaf (255)))) (.branch (.branch (.branch (.leaf (221)) (.leaf (189))) (.branch (.leaf (223)) (.leaf (254)))) (.branch (.branch (.leaf (223)) (.leaf (254))) (.leaf (255))))) (.branch (.branch (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (189))) (.leaf (254))) (.branch (.branch (.leaf (223)) (.leaf (253))) (.branch (.leaf (255)) (.leaf (191))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (253))) (.branch (.leaf (223)) (.leaf (254)))) (.branch (.branch (.leaf (252)) (.leaf (255))) (.branch (.leaf (191)) (.leaf (255))))))

def supportMasks_rooteeeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeeoee) (supportMasks_rooteeeoeo)

def supportMasks_rooteeeooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (254)) (.leaf (191))) (.leaf (254))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (189)) (.leaf (223))) (.branch (.leaf (191)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (223)) (.leaf (254)))) (.branch (.branch (.leaf (254)) (.leaf (223))) (.branch (.leaf (191)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255)))) (.leaf (254))) (.branch (.branch (.branch (.leaf (189)) (.leaf (223))) (.branch (.leaf (223)) (.leaf (191)))) (.branch (.branch (.leaf (253)) (.leaf (223))) (.branch (.leaf (254)) (.leaf (191))))))

def supportMasks_rooteeeooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (191))) (.leaf (191))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.leaf (255)) (.branch (.leaf (191)) (.leaf (254))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (221))) (.branch (.leaf (254)) (.leaf (191)))) (.branch (.leaf (254)) (.branch (.leaf (191)) (.leaf (254)))))) (.branch (.branch (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.branch (.leaf (189)) (.leaf (254))) (.leaf (191))) (.branch (.branch (.leaf (191)) (.leaf (252))) (.branch (.leaf (191)) (.leaf (254))))))

def supportMasks_rooteeeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeeooe) (supportMasks_rooteeeooo)

def supportMasks_rooteeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeeoe) (supportMasks_rooteeeoo)

def supportMasks_rooteee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeee) (supportMasks_rooteeeo)

def supportMasks_rooteeoeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (154)) (.leaf (254))) (.leaf (255))) (.leaf (254))) (.branch (.branch (.leaf (255)) (.leaf (221))) (.branch (.leaf (255)) (.leaf (252))))) (.branch (.branch (.branch (.leaf (171)) (.leaf (191))) (.branch (.leaf (223)) (.leaf (254)))) (.branch (.branch (.leaf (255)) (.leaf (221))) (.branch (.leaf (223)) (.leaf (254)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (218)) (.leaf (191))) (.leaf (191))) (.leaf (253))) (.branch (.branch (.leaf (191)) (.leaf (189))) (.leaf (254)))) (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (254))) (.branch (.leaf (255)) (.leaf (254)))))

def supportMasks_rooteeoeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (185)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (223)) (.leaf (254)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.leaf (255)))) (.branch (.branch (.leaf (191)) (.branch (.leaf (255)) (.leaf (189)))) (.branch (.branch (.leaf (255)) (.leaf (221))) (.leaf (255))))) (.branch (.branch (.branch (.branch (.branch (.leaf (191)) (.leaf (254))) (.leaf (191))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (254))))) (.branch (.leaf (255)) (.branch (.branch (.leaf (189)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255))))))

def supportMasks_rooteeoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeoeee) (supportMasks_rooteeoeeo)

def supportMasks_rooteeoeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (222)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (221)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (221)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.leaf (254)) (.leaf (221))) (.leaf (255)))) (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (254))))))

def supportMasks_rooteeoeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (254))) (.leaf (223))) (.leaf (223))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (223)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (221)))) (.branch (.branch (.leaf (221)) (.leaf (254))) (.branch (.leaf (223)) (.leaf (255)))))) (.branch (.branch (.branch (.leaf (255)) (.branch (.leaf (254)) (.leaf (222)))) (.branch (.leaf (221)) (.branch (.leaf (223)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (221))) (.branch (.leaf (252)) (.leaf (222)))) (.branch (.branch (.leaf (254)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (255))))))

def supportMasks_rooteeoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeoeoe) (supportMasks_rooteeoeoo)

def supportMasks_rooteeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeoee) (supportMasks_rooteeoeo)

def supportMasks_rooteeooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (221))) (.leaf (255))) (.branch (.leaf (189)) (.leaf (191)))) (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (253))))) (.branch (.branch (.leaf (254)) (.branch (.leaf (255)) (.leaf (221)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (191)) (.leaf (253)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (235)) (.leaf (254))) (.leaf (254))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.branch (.leaf (191)) (.leaf (254))) (.leaf (221)))) (.branch (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (189)))) (.branch (.leaf (255)) (.leaf (221)))))

def supportMasks_rooteeooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (255))) (.leaf (255))) (.leaf (255))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (255)))) (.branch (.branch (.leaf (254)) (.branch (.leaf (191)) (.leaf (254)))) (.branch (.branch (.leaf (254)) (.leaf (191))) (.leaf (255))))) (.branch (.branch (.branch (.branch (.branch (.leaf (254)) (.leaf (253))) (.leaf (254))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.leaf (254)) (.branch (.leaf (255)) (.leaf (221))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.branch (.leaf (191)) (.leaf (223))) (.branch (.leaf (221)) (.leaf (255))))))

def supportMasks_rooteeooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeooee) (supportMasks_rooteeooeo)

def supportMasks_rooteeoooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (222)) (.leaf (221))) (.leaf (255))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (189)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (189)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (189)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (221)) (.leaf (223))) (.leaf (255))) (.branch (.leaf (191)) (.leaf (255)))) (.leaf (255))) (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (221)))) (.branch (.branch (.leaf (222)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (221))))))

def supportMasks_rooteeoooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (219)) (.leaf (221))) (.leaf (191))) (.branch (.leaf (254)) (.leaf (191)))) (.branch (.branch (.leaf (253)) (.leaf (223))) (.branch (.leaf (189)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (223)) (.leaf (191))) (.leaf (191))) (.branch (.leaf (255)) (.branch (.leaf (189)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (223)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (255)) (.leaf (189)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (223))))) (.branch (.branch (.leaf (254)) (.branch (.leaf (221)) (.leaf (189)))) (.branch (.leaf (191)) (.branch (.leaf (221)) (.leaf (255))))))

def supportMasks_rooteeooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeoooe) (supportMasks_rooteeoooo)

def supportMasks_rooteeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeooe) (supportMasks_rooteeooo)

def supportMasks_rooteeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteeoe) (supportMasks_rooteeoo)

def supportMasks_rootee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteee) (supportMasks_rooteeo)

def supportMasks_rooteoeeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (154)) (.leaf (223))) (.leaf (255))) (.leaf (254))) (.branch (.branch (.leaf (255)) (.leaf (189))) (.branch (.leaf (254)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (202)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (255)) (.leaf (189))) (.branch (.leaf (253)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (210)) (.leaf (191))) (.leaf (254))) (.branch (.leaf (255)) (.leaf (253)))) (.branch (.leaf (191)) (.branch (.leaf (254)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (221))) (.branch (.leaf (221)) (.leaf (254)))) (.branch (.leaf (255)) (.branch (.leaf (254)) (.leaf (223))))))

def supportMasks_rooteoeeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (187)) (.leaf (255))) (.leaf (223))) (.branch (.leaf (223)) (.leaf (254)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (255)) (.leaf (189))) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.leaf (254))) (.branch (.leaf (254)) (.leaf (223)))) (.branch (.leaf (255)) (.leaf (223)))) (.branch (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (223)) (.leaf (255))))))

def supportMasks_rooteoeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteoeeee) (supportMasks_rooteoeeeo)

def supportMasks_rooteoeeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (223))) (.leaf (254))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (223)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (189)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (189)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (250)) (.leaf (254))) (.leaf (255))) (.branch (.leaf (221)) (.leaf (255)))) (.branch (.branch (.leaf (221)) (.leaf (191))) (.leaf (254)))) (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.leaf (255)) (.leaf (254)))))

def supportMasks_rooteoeeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (223))) (.leaf (223))) (.branch (.leaf (255)) (.leaf (253)))) (.branch (.leaf (255)) (.branch (.leaf (223)) (.leaf (222))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (191))) (.branch (.leaf (221)) (.leaf (191)))) (.branch (.branch (.leaf (189)) (.leaf (221))) (.leaf (223))))) (.branch (.branch (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (254)) (.leaf (223)))) (.branch (.branch (.leaf (189)) (.leaf (191))) (.branch (.leaf (223)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (254)) (.leaf (191))) (.branch (.leaf (221)) (.leaf (223)))) (.branch (.branch (.leaf (254)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (223))))))

def supportMasks_rooteoeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteoeeoe) (supportMasks_rooteoeeoo)

def supportMasks_rooteoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteoeee) (supportMasks_rooteoeeo)

def supportMasks_rooteoeoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (191))) (.leaf (255))) (.leaf (191))) (.leaf (255))) (.branch (.branch (.branch (.leaf (201)) (.leaf (221))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (223)) (.leaf (255))) (.branch (.leaf (191)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (235)) (.leaf (254))) (.leaf (221))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.leaf (252)) (.leaf (254))) (.leaf (191)))) (.branch (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (223)) (.leaf (255))) (.leaf (191)))))

def supportMasks_rooteoeoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (250)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (254)) (.leaf (223))) (.leaf (255)))) (.branch (.branch (.branch (.leaf (254)) (.leaf (221))) (.leaf (254))) (.branch (.branch (.leaf (223)) (.leaf (254))) (.leaf (255))))) (.branch (.branch (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (221))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.branch (.leaf (222)) (.leaf (223))) (.branch (.leaf (255)) (.leaf (191))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (223))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.leaf (191)) (.leaf (223))) (.branch (.leaf (191)) (.leaf (255))))))

def supportMasks_rooteoeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteoeoee) (supportMasks_rooteoeoeo)

def supportMasks_rooteoeooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (222)) (.leaf (189))) (.leaf (255))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (221)) (.leaf (223))) (.branch (.leaf (191)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (255)) (.leaf (223))) (.branch (.leaf (191)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (191)) (.leaf (253))) (.leaf (255))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (255)))) (.branch (.branch (.branch (.leaf (221)) (.leaf (222))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.leaf (223)) (.branch (.leaf (255)) (.leaf (189))))))

def supportMasks_rooteoeooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (219)) (.leaf (191))) (.leaf (191))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (255)) (.leaf (223))) (.branch (.leaf (191)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (252))) (.branch (.leaf (254)) (.leaf (191)))) (.branch (.leaf (255)) (.branch (.leaf (191)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (253)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (254)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (221)) (.leaf (254))) (.leaf (191))) (.branch (.leaf (191)) (.branch (.leaf (189)) (.leaf (255))))))

def supportMasks_rooteoeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteoeooe) (supportMasks_rooteoeooo)

def supportMasks_rooteoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteoeoe) (supportMasks_rooteoeoo)

def supportMasks_rooteoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteoee) (supportMasks_rooteoeo)

def supportMasks_rooteooeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (191))) (.leaf (255))) (.leaf (254))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (171)) (.leaf (191))) (.branch (.leaf (223)) (.leaf (191)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (218)) (.leaf (221))) (.leaf (191))) (.branch (.leaf (223)) (.leaf (252)))) (.branch (.branch (.leaf (191)) (.leaf (221))) (.leaf (191)))) (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (254))) (.branch (.branch (.leaf (255)) (.leaf (253))) (.leaf (191)))))

def supportMasks_rooteooeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (217)) (.leaf (255))) (.leaf (255))) (.leaf (255))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254))))) (.branch (.branch (.branch (.leaf (189)) (.leaf (191))) (.branch (.leaf (253)) (.leaf (221)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (255))))) (.branch (.branch (.branch (.branch (.branch (.leaf (221)) (.leaf (255))) (.leaf (191))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.leaf (253)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (191))))) (.branch (.branch (.leaf (255)) (.branch (.leaf (253)) (.leaf (255)))) (.branch (.branch (.leaf (221)) (.leaf (255))) (.branch (.leaf (191)) (.leaf (255))))))

def supportMasks_rooteooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteooeee) (supportMasks_rooteooeeo)

def supportMasks_rooteooeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (255)) (.leaf (191))) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (252)) (.leaf (255))) (.branch (.leaf (223)) (.leaf (221)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.branch (.leaf (191)) (.leaf (253))) (.branch (.leaf (223)) (.leaf (191)))) (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (191))))))

def supportMasks_rooteooeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (191))) (.leaf (254))) (.branch (.leaf (223)) (.leaf (222)))) (.branch (.leaf (255)) (.branch (.leaf (254)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (252)))) (.branch (.leaf (254)) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.branch (.leaf (191)) (.leaf (254))) (.branch (.leaf (191)) (.leaf (254)))) (.branch (.branch (.leaf (254)) (.leaf (221))) (.branch (.leaf (191)) (.leaf (255))))))

def supportMasks_rooteooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteooeoe) (supportMasks_rooteooeoo)

def supportMasks_rooteooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteooee) (supportMasks_rooteooeo)

def supportMasks_rooteoooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (221)) (.leaf (189)))) (.branch (.branch (.leaf (223)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (252)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (221)) (.leaf (223)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (235)) (.leaf (255))) (.leaf (254))) (.branch (.leaf (191)) (.leaf (253)))) (.branch (.leaf (191)) (.leaf (254)))) (.branch (.branch (.branch (.leaf (223)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (221)))) (.branch (.leaf (255)) (.leaf (254)))))

def supportMasks_rooteoooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (255))) (.leaf (255))) (.leaf (255))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (191))) (.branch (.leaf (191)) (.leaf (255))))) (.branch (.branch (.branch (.branch (.branch (.leaf (255)) (.leaf (223))) (.leaf (254))) (.branch (.leaf (189)) (.leaf (255)))) (.branch (.leaf (191)) (.branch (.leaf (255)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (223)) (.leaf (191))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.branch (.leaf (189)) (.leaf (254))) (.branch (.leaf (254)) (.leaf (255))))))

def supportMasks_rooteoooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteoooee) (supportMasks_rooteoooeo)

def supportMasks_rooteooooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (250)) (.leaf (254))) (.leaf (255))) (.branch (.leaf (255)) (.leaf (221)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (221)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (221)) (.leaf (223))) (.leaf (254))) (.branch (.branch (.leaf (255)) (.leaf (191))) (.branch (.leaf (221)) (.leaf (223)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (252)) (.leaf (222))) (.leaf (223))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (255)))) (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (254))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254))))))

def supportMasks_rooteooooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (218)) (.leaf (252))) (.leaf (221))) (.branch (.leaf (255)) (.leaf (189)))) (.branch (.branch (.leaf (223)) (.leaf (254))) (.branch (.leaf (221)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (223)) (.leaf (191))) (.branch (.leaf (191)) (.leaf (221)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (221)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (222)) (.leaf (223))) (.leaf (223))) (.branch (.leaf (255)) (.leaf (221)))) (.branch (.branch (.leaf (255)) (.leaf (191))) (.branch (.leaf (255)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (254)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (221)))) (.branch (.branch (.leaf (221)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (255))))))

def supportMasks_rooteoooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteooooe) (supportMasks_rooteooooo)

def supportMasks_rooteooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteoooe) (supportMasks_rooteoooo)

def supportMasks_rooteoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteooe) (supportMasks_rooteooo)

def supportMasks_rooteo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rooteoe) (supportMasks_rooteoo)

def supportMasks_roote : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootee) (supportMasks_rooteo)

def supportMasks_rootoeeeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (218)) (.leaf (223))) (.leaf (254))) (.branch (.leaf (254)) (.leaf (221)))) (.branch (.branch (.leaf (255)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (219)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (255)) (.leaf (191))) (.leaf (255))))) (.branch (.branch (.branch (.branch (.branch (.leaf (194)) (.leaf (191))) (.leaf (254))) (.branch (.leaf (255)) (.leaf (253)))) (.branch (.branch (.leaf (254)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (189))) (.branch (.leaf (221)) (.leaf (254)))) (.branch (.leaf (255)) (.branch (.leaf (254)) (.leaf (223))))))

def supportMasks_rootoeeeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (187)) (.leaf (254))) (.leaf (223))) (.branch (.leaf (253)) (.leaf (254)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (255)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (222)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.leaf (254))) (.branch (.leaf (221)) (.leaf (223)))) (.branch (.leaf (255)) (.leaf (223)))) (.branch (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (191)) (.leaf (254))) (.branch (.leaf (223)) (.leaf (254))))))

def supportMasks_rootoeeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeeeee) (supportMasks_rootoeeeeo)

def supportMasks_rootoeeeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (223))) (.leaf (254))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (223)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (235)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (221)) (.leaf (223)))) (.branch (.branch (.leaf (189)) (.leaf (191))) (.leaf (254)))) (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.leaf (255)) (.leaf (254)))))

def supportMasks_rootoeeeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (250)) (.leaf (223))) (.leaf (253))) (.leaf (255))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (253)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (189)) (.leaf (191)))) (.branch (.branch (.leaf (191)) (.leaf (189))) (.branch (.leaf (253)) (.leaf (223)))))) (.branch (.branch (.branch (.leaf (255)) (.branch (.leaf (254)) (.leaf (223)))) (.branch (.leaf (191)) (.leaf (253)))) (.branch (.branch (.branch (.leaf (254)) (.leaf (191))) (.branch (.leaf (189)) (.leaf (223)))) (.branch (.branch (.leaf (254)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (223))))))

def supportMasks_rootoeeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeeeoe) (supportMasks_rootoeeeoo)

def supportMasks_rootoeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeeee) (supportMasks_rootoeeeo)

def supportMasks_rootoeeoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (191))) (.leaf (255))) (.leaf (191))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (255)))) (.branch (.branch (.branch (.leaf (201)) (.leaf (221))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (223)) (.leaf (254))) (.branch (.leaf (191)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (218)) (.leaf (254))) (.leaf (221))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.leaf (221)) (.leaf (254))) (.leaf (191)))) (.branch (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.leaf (223)) (.leaf (191)))))

def supportMasks_rootoeeoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (250)) (.leaf (255))) (.leaf (254))) (.leaf (255))) (.branch (.branch (.leaf (221)) (.leaf (223))) (.branch (.leaf (254)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (254)) (.leaf (221))) (.branch (.leaf (223)) (.leaf (254)))) (.branch (.branch (.leaf (223)) (.leaf (254))) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (221))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.leaf (223)) (.branch (.leaf (254)) (.leaf (191))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (223))) (.branch (.leaf (223)) (.leaf (255)))) (.branch (.branch (.leaf (191)) (.leaf (253))) (.branch (.leaf (191)) (.leaf (255))))))

def supportMasks_rootoeeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeeoee) (supportMasks_rootoeeoeo)

def supportMasks_rootoeeooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (254)) (.leaf (191))) (.leaf (255))) (.branch (.leaf (254)) (.leaf (191)))) (.branch (.branch (.leaf (221)) (.leaf (223))) (.branch (.leaf (191)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (254)) (.leaf (223))) (.branch (.leaf (191)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (255)))) (.branch (.branch (.branch (.leaf (221)) (.leaf (223))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.leaf (223)) (.branch (.leaf (255)) (.leaf (191))))))

def supportMasks_rootoeeooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (249)) (.leaf (191))) (.leaf (191))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (255)) (.leaf (253))) (.branch (.leaf (191)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (221))) (.branch (.leaf (254)) (.leaf (191)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (191)) (.leaf (255)))))) (.branch (.branch (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.branch (.leaf (221)) (.leaf (254))) (.leaf (191))) (.branch (.branch (.leaf (191)) (.leaf (252))) (.branch (.leaf (191)) (.leaf (255))))))

def supportMasks_rootoeeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeeooe) (supportMasks_rootoeeooo)

def supportMasks_rootoeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeeoe) (supportMasks_rootoeeoo)

def supportMasks_rootoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeee) (supportMasks_rootoeeo)

def supportMasks_rootoeoeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (154)) (.leaf (254))) (.leaf (255))) (.leaf (254))) (.branch (.leaf (254)) (.branch (.leaf (255)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (171)) (.leaf (191))) (.branch (.leaf (223)) (.leaf (254)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (223)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (218)) (.leaf (189))) (.leaf (191))) (.branch (.leaf (223)) (.leaf (253)))) (.branch (.branch (.leaf (191)) (.leaf (221))) (.leaf (254)))) (.branch (.leaf (254)) (.branch (.leaf (255)) (.leaf (254)))))

def supportMasks_rootoeoeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (217)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (222)) (.leaf (255)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.leaf (255)))) (.branch (.branch (.leaf (191)) (.branch (.leaf (255)) (.leaf (221)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (255))))) (.branch (.branch (.branch (.branch (.branch (.leaf (189)) (.leaf (255))) (.leaf (191))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (254))))) (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (255))) (.branch (.branch (.leaf (221)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255))))))

def supportMasks_rootoeoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeoeee) (supportMasks_rootoeoeeo)

def supportMasks_rootoeoeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (254)) (.leaf (191))) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.leaf (254)))) (.branch (.branch (.branch (.leaf (252)) (.leaf (254))) (.branch (.leaf (253)) (.leaf (189)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (254))))) (.branch (.branch (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (254))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.leaf (254)) (.leaf (221))) (.leaf (255)))) (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (253)) (.leaf (254)))) (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (191))))))

def supportMasks_rootoeoeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (254))) (.leaf (222))) (.leaf (223))) (.branch (.leaf (255)) (.branch (.leaf (254)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (221)))) (.branch (.leaf (254)) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (254))) (.leaf (254))) (.branch (.branch (.leaf (254)) (.leaf (221))) (.branch (.leaf (255)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (221))) (.branch (.leaf (252)) (.leaf (254)))) (.branch (.branch (.leaf (254)) (.leaf (189))) (.branch (.leaf (191)) (.leaf (255))))))

def supportMasks_rootoeoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeoeoe) (supportMasks_rootoeoeoo)

def supportMasks_rootoeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeoee) (supportMasks_rootoeoeo)

def supportMasks_rootoeooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (221))) (.leaf (255))) (.branch (.leaf (221)) (.leaf (191)))) (.branch (.branch (.leaf (253)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (254))) (.branch (.leaf (254)) (.leaf (221)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (189)) (.leaf (223)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (235)) (.leaf (255))) (.leaf (254))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.branch (.leaf (191)) (.leaf (254))) (.leaf (221)))) (.branch (.branch (.branch (.leaf (253)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (221)))) (.branch (.leaf (255)) (.leaf (221)))))

def supportMasks_rootoeooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (255))) (.leaf (255))) (.leaf (255))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (255)))) (.branch (.branch (.leaf (254)) (.branch (.leaf (191)) (.leaf (254)))) (.branch (.leaf (191)) (.leaf (255))))) (.branch (.branch (.branch (.branch (.branch (.leaf (255)) (.leaf (223))) (.leaf (254))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.branch (.leaf (191)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (221))))) (.branch (.branch (.branch (.leaf (253)) (.leaf (254))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.branch (.leaf (191)) (.leaf (222))) (.branch (.leaf (221)) (.leaf (255))))))

def supportMasks_rootoeooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeooee) (supportMasks_rootoeooeo)

def supportMasks_rootoeoooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (250)) (.leaf (254))) (.leaf (255))) (.branch (.leaf (255)) (.leaf (189)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (221)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (221)) (.leaf (253))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (255)) (.leaf (191))) (.branch (.leaf (221)) (.leaf (253)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (221)) (.leaf (223))) (.leaf (253))) (.branch (.leaf (191)) (.leaf (255)))) (.leaf (255))) (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (221)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254))))))

def supportMasks_rootoeoooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (218)) (.leaf (221))) (.leaf (189))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (223)) (.leaf (254))) (.branch (.leaf (221)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (223)) (.leaf (191))) (.branch (.leaf (191)) (.leaf (189)))) (.branch (.leaf (255)) (.branch (.leaf (221)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (223)) (.leaf (253))) (.leaf (253))) (.branch (.leaf (255)) (.leaf (221)))) (.branch (.branch (.leaf (255)) (.leaf (191))) (.branch (.leaf (255)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (254)) (.leaf (191))) (.leaf (221))) (.branch (.branch (.leaf (189)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (255))))))

def supportMasks_rootoeooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeoooe) (supportMasks_rootoeoooo)

def supportMasks_rootoeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeooe) (supportMasks_rootoeooo)

def supportMasks_rootoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoeoe) (supportMasks_rootoeoo)

def supportMasks_rootoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoee) (supportMasks_rootoeo)

def supportMasks_rootooeeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (154)) (.leaf (223))) (.leaf (255))) (.leaf (254))) (.branch (.branch (.leaf (255)) (.leaf (221))) (.branch (.leaf (255)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (171)) (.leaf (191))) (.branch (.leaf (253)) (.leaf (254)))) (.branch (.branch (.leaf (255)) (.leaf (221))) (.branch (.leaf (223)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (218)) (.leaf (191))) (.leaf (191))) (.branch (.leaf (255)) (.leaf (253)))) (.branch (.leaf (191)) (.branch (.leaf (254)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (221))) (.leaf (254))) (.branch (.leaf (255)) (.branch (.leaf (254)) (.leaf (223))))))

def supportMasks_rootooeeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (187)) (.leaf (255))) (.leaf (223))) (.branch (.leaf (223)) (.leaf (254)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255))))) (.branch (.branch (.leaf (191)) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (255)) (.leaf (221))) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.leaf (191))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.leaf (255)) (.leaf (223)))) (.branch (.leaf (255)) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (223)) (.leaf (255))))))

def supportMasks_rootooeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootooeeee) (supportMasks_rootooeeeo)

def supportMasks_rootooeeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (255))) (.leaf (254))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (223)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (221)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (221)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (250)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.leaf (221)) (.leaf (189))) (.leaf (255)))) (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (254))))))

def supportMasks_rootooeeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (222))) (.leaf (223))) (.branch (.leaf (253)) (.leaf (223)))) (.branch (.leaf (255)) (.branch (.leaf (223)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (254)) (.leaf (191))) (.branch (.leaf (221)) (.leaf (189)))) (.branch (.leaf (221)) (.branch (.leaf (223)) (.leaf (255)))))) (.branch (.branch (.branch (.leaf (255)) (.branch (.leaf (254)) (.leaf (223)))) (.branch (.branch (.leaf (221)) (.leaf (189))) (.branch (.leaf (223)) (.leaf (252))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (189))) (.branch (.leaf (221)) (.leaf (223)))) (.branch (.branch (.leaf (254)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (255))))))

def supportMasks_rootooeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootooeeoe) (supportMasks_rootooeeoo)

def supportMasks_rootooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootooeee) (supportMasks_rootooeeo)

def supportMasks_rootooeoee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (250)) (.leaf (189))) (.leaf (255))) (.leaf (191))) (.leaf (255))) (.branch (.branch (.leaf (254)) (.branch (.leaf (255)) (.leaf (189)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (191)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (235)) (.leaf (254))) (.leaf (254))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.branch (.leaf (252)) (.leaf (254))) (.leaf (189)))) (.branch (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.leaf (255)) (.leaf (189)))))

def supportMasks_rootooeoeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (250)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.leaf (254)) (.leaf (223))) (.leaf (255)))) (.branch (.leaf (254)) (.branch (.leaf (254)) (.leaf (255))))) (.branch (.branch (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.leaf (254))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.branch (.leaf (254)) (.leaf (223))) (.branch (.leaf (255)) (.leaf (189))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (223))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.leaf (191)) (.leaf (223))) (.branch (.leaf (189)) (.leaf (255))))))

def supportMasks_rootooeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootooeoee) (supportMasks_rootooeoeo)

def supportMasks_rootooeooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (222)) (.leaf (221))) (.leaf (255))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (191)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (191)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (189)) (.leaf (223))) (.leaf (255))) (.branch (.leaf (191)) (.leaf (255)))) (.leaf (255))) (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (189)))) (.branch (.branch (.leaf (223)) (.leaf (222))) (.branch (.leaf (255)) (.leaf (221))))))

def supportMasks_rootooeooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (219)) (.leaf (189))) (.leaf (191))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (255)) (.leaf (223))) (.branch (.leaf (191)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (253)) (.leaf (252))) (.leaf (191))) (.branch (.leaf (255)) (.branch (.leaf (191)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (223)) (.leaf (255))) (.leaf (255))) (.branch (.leaf (254)) (.leaf (191)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (253))))) (.branch (.branch (.leaf (254)) (.branch (.leaf (189)) (.leaf (191)))) (.branch (.leaf (191)) (.branch (.leaf (221)) (.leaf (255))))))

def supportMasks_rootooeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootooeooe) (supportMasks_rootooeooo)

def supportMasks_rootooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootooeoe) (supportMasks_rootooeoo)

def supportMasks_rootooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootooee) (supportMasks_rootooeo)

def supportMasks_rootoooeee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (191))) (.leaf (254))) (.branch (.leaf (191)) (.leaf (254)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (255)))) (.branch (.branch (.branch (.leaf (171)) (.leaf (191))) (.branch (.leaf (222)) (.leaf (191)))) (.branch (.branch (.leaf (253)) (.leaf (254))) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (218)) (.leaf (221))) (.leaf (191))) (.branch (.leaf (223)) (.leaf (253)))) (.branch (.branch (.leaf (189)) (.leaf (254))) (.leaf (191)))) (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.branch (.leaf (254)) (.leaf (191)))) (.branch (.branch (.leaf (253)) (.leaf (223))) (.leaf (191)))))

def supportMasks_rootoooeeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (250)) (.leaf (254))) (.leaf (255))) (.leaf (255))) (.branch (.branch (.leaf (189)) (.leaf (255))) (.leaf (255)))) (.branch (.branch (.branch (.leaf (221)) (.leaf (191))) (.branch (.leaf (223)) (.leaf (254)))) (.branch (.branch (.leaf (253)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (254)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (221)) (.leaf (255))) (.leaf (191))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.leaf (223)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (191))))) (.branch (.branch (.leaf (255)) (.branch (.leaf (223)) (.leaf (255)))) (.branch (.branch (.leaf (252)) (.leaf (255))) (.branch (.leaf (191)) (.leaf (254))))))

def supportMasks_rootoooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoooeee) (supportMasks_rootoooeeo)

def supportMasks_rootoooeoe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (255)) (.leaf (191))) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (191)) (.leaf (253))) (.branch (.leaf (191)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (223)) (.leaf (221)))) (.branch (.branch (.leaf (254)) (.leaf (253))) (.branch (.leaf (191)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (191)) (.leaf (255))) (.leaf (255))) (.leaf (254))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.branch (.leaf (191)) (.leaf (223))) (.branch (.leaf (223)) (.leaf (191)))) (.branch (.branch (.leaf (255)) (.leaf (253))) (.branch (.leaf (255)) (.leaf (191))))))

def supportMasks_rootoooeoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (191))) (.leaf (254))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.leaf (255)) (.branch (.leaf (191)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (189))) (.branch (.leaf (254)) (.leaf (252)))) (.branch (.leaf (254)) (.branch (.leaf (191)) (.leaf (255)))))) (.branch (.branch (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.leaf (254)) (.leaf (255)))) (.branch (.branch (.branch (.leaf (191)) (.leaf (254))) (.leaf (191))) (.branch (.branch (.leaf (254)) (.leaf (221))) (.branch (.leaf (191)) (.leaf (255))))))

def supportMasks_rootoooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoooeoe) (supportMasks_rootoooeoo)

def supportMasks_rootoooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoooee) (supportMasks_rootoooeo)

def supportMasks_rootooooee : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.leaf (254)) (.leaf (253))) (.branch (.leaf (254)) (.leaf (221)))) (.branch (.branch (.leaf (223)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (191)) (.leaf (254))) (.branch (.leaf (255)) (.leaf (252)))) (.branch (.branch (.leaf (191)) (.leaf (254))) (.branch (.leaf (221)) (.leaf (223)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (234)) (.leaf (255))) (.leaf (254))) (.branch (.leaf (191)) (.leaf (223)))) (.branch (.leaf (191)) (.leaf (254)))) (.branch (.branch (.branch (.leaf (223)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (254)))))

def supportMasks_rootooooeo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (251)) (.leaf (253))) (.leaf (255))) (.leaf (255))) (.branch (.leaf (255)) (.branch (.leaf (255)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (255)) (.leaf (254))) (.leaf (191))) (.branch (.leaf (191)) (.branch (.leaf (255)) (.leaf (253)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (255)) (.leaf (223))) (.leaf (254))) (.branch (.leaf (221)) (.leaf (255)))) (.branch (.leaf (191)) (.branch (.leaf (255)) (.leaf (253))))) (.branch (.branch (.branch (.leaf (223)) (.leaf (191))) (.branch (.leaf (191)) (.leaf (255)))) (.branch (.branch (.leaf (221)) (.leaf (254))) (.branch (.leaf (254)) (.leaf (253))))))

def supportMasks_rootooooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootooooee) (supportMasks_rootooooeo)

def supportMasks_rootoooooe : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (187)) (.leaf (254))) (.leaf (255))) (.branch (.leaf (255)) (.leaf (221)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (223))))) (.branch (.branch (.branch (.leaf (252)) (.leaf (223))) (.branch (.leaf (255)) (.leaf (191)))) (.branch (.branch (.leaf (254)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (223)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (252)) (.leaf (255))) (.leaf (223))) (.branch (.leaf (189)) (.leaf (253)))) (.leaf (255))) (.branch (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (191)) (.leaf (255))) (.branch (.leaf (255)) (.leaf (254))))))

def supportMasks_rootoooooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (.branch (.branch (.branch (.branch (.branch (.leaf (202)) (.leaf (252))) (.leaf (221))) (.branch (.leaf (255)) (.leaf (221)))) (.branch (.branch (.leaf (223)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (255))))) (.branch (.branch (.branch (.leaf (222)) (.leaf (191))) (.branch (.leaf (191)) (.leaf (221)))) (.branch (.branch (.leaf (254)) (.leaf (255))) (.branch (.leaf (254)) (.leaf (255)))))) (.branch (.branch (.branch (.branch (.branch (.leaf (222)) (.leaf (223))) (.leaf (223))) (.branch (.leaf (255)) (.leaf (254)))) (.branch (.branch (.leaf (254)) (.leaf (191))) (.leaf (255)))) (.branch (.branch (.branch (.leaf (254)) (.leaf (191))) (.branch (.leaf (254)) (.leaf (253)))) (.branch (.branch (.leaf (221)) (.leaf (189))) (.branch (.leaf (254)) (.leaf (255))))))

def supportMasks_rootooooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoooooe) (supportMasks_rootoooooo)

def supportMasks_rootoooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootooooe) (supportMasks_rootooooo)

def supportMasks_rootooo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoooe) (supportMasks_rootoooo)

def supportMasks_rootoo : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootooe) (supportMasks_rootooo)

def supportMasks_rooto : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_rootoe) (supportMasks_rootoo)

def supportMasks_root : OpenTuring.Encoding.LookupTree (Nat) :=
  .branch (supportMasks_roote) (supportMasks_rooto)

def supportMasks : OpenTuring.Encoding.LookupTree (Nat) := supportMasks_root

end NFCS149.RegisterProgram
